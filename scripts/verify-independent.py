#!/usr/bin/env python3
"""Export the submitted closure; replay it in read-only, networkless sandboxes."""
from pathlib import Path
import datetime, hashlib, json, os, platform, re, shutil, subprocess, sys, time
ROOT=Path(__file__).resolve().parents[1]
assert platform.system()=='Linux','Independent sandboxed replay requires Linux/bubblewrap.'
out=ROOT/'.lake/palomar-replay';out.mkdir(exist_ok=True)
evidence=ROOT/'verification'
prefix=Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip())
leanpath=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=ROOT,text=True).strip()
config=json.loads((ROOT/'comparator.json').read_text())
source=(prefix/'src/lean/lake/Lake/CLI/Check.lean').read_text()
body=re.search(r'^def primitiveTargets[^\n]*\n(.*?)^def ',source,re.M|re.S).group(1)
body='\n'.join(s.split('--',1)[0] for s in body.splitlines())
primitives=re.findall(r'``([\w.]+)',body)
assert len(primitives)>=20
targets=['Quot','Quot.mk','Quot.lift','Quot.ind',*config['theorem_names'],*config['permitted_axioms'],*primitives]
bwrap=shutil.which('bwrap')
assert subprocess.check_output([bwrap,'--version'],text=True).strip()=='bubblewrap 0.12.0'
sandbox=[bwrap,'--die-with-parent','--new-session','--unshare-all','--ro-bind','/','/','--proc','/proc','--dev','/dev','--tmpfs','/tmp','--tmpfs','/home','--tmpfs','/root','--tmpfs','/run','--tmpfs','/var','--ro-bind',str(prefix),str(prefix),'--ro-bind',str(ROOT),str(ROOT),'--chdir','/tmp']
env={'PATH':str(prefix/'bin')+':/usr/bin:/bin','LEAN_PATH':leanpath,'LANG':'C.UTF-8','LEAN_ABORT_ON_PANIC':'1'}
results=[]
def record(name,cmd,stdout_path=None):
    start=time.monotonic();item={'name':name,'command':cmd,'started_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
    log=evidence/(name+'.log')
    with log.open('w') as err:
        if stdout_path:
            with stdout_path.open('w') as output:proc=subprocess.run(sandbox+cmd,env=env,stdout=output,stderr=err)
        else:proc=subprocess.run(sandbox+cmd,env=env,stdout=err,stderr=subprocess.STDOUT)
    item.update(exit_code=proc.returncode,seconds=round(time.monotonic()-start,3),log=log.name)
    results.append(item); print(json.dumps(item),flush=True)
    return proc.returncode
export=out/'solution.ndjson'
if record('export',[str(prefix/'bin/leanexport'),'Solution','--',*targets],export):sys.exit(1)
digest=hashlib.sha256(export.read_bytes()).hexdigest()
nanoda_config=out/'nanoda.json'
nanoda_config.write_text(json.dumps({'export_file_path':str(export),'use_stdin':False,'permitted_axioms':config['permitted_axioms'],'unpermitted_axiom_hard_error':True,'nat_extension':True,'string_extension':True,'num_threads':4,'print_success_message':True},indent=2)+'\n')
record('lean-replay',[str(prefix/'bin/leanchecker'),'--silent','--from-export',str(export)])
record('nanoda',[str(prefix/'bin/nanoda_bin'),str(nanoda_config)])
record('con-ron',[str(prefix/'bin/con-ron'),'--verified','--jobs=2','--progress=1000',str(export)])
report={'solution_export_sha256':digest,'solution_export_bytes':export.stat().st_size,'source_manifest_sha256':hashlib.sha256((evidence/'source-sha256.txt').read_bytes()).hexdigest(),'targets':targets,'tools':{n:hashlib.sha256((prefix/'bin'/n).read_bytes()).hexdigest() for n in ['lean','leanexport','leanchecker','nanoda_bin','con-ron']},'checks':results,'environment':{'uname':platform.uname()._asdict(),'lean_version':subprocess.check_output(['lean','--version'],text=True).strip()},'bwrap_sha256':hashlib.sha256(Path(bwrap).read_bytes()).hexdigest(),'bwrap_version':subprocess.check_output([bwrap,'--version'],text=True).strip(),'sandbox':'bubblewrap --unshare-all; read-only filesystem; no network; no writable source/export path'}
(evidence/'independent-results.json').write_text(json.dumps(report,indent=2)+'\n')
sys.exit(int(any(r['exit_code'] for r in results)))
