#!/usr/bin/env python3
"""Negative controls in disposable copies, never in the proof development."""
from pathlib import Path
import hashlib, json, shutil, subprocess, tempfile
ROOT=Path(__file__).resolve().parents[1]
parent=ROOT/'.lake/comparator-controls';parent.mkdir(exist_ok=True)
results=[]
for name in ['changed-statement','unproved-solution']:
    dest=Path(tempfile.mkdtemp(prefix=name+'-',dir=parent))
    for f in ['Challenge.lean','Solution.lean','lakefile.toml','lake-manifest.json','lean-toolchain','comparator.json']:
        shutil.copyfile(ROOT/f,dest/f)
    shutil.copytree(ROOT/'PrescribedRainbowCycles',dest/'PrescribedRainbowCycles')
    (dest/'.lake').mkdir()
    # Default Comparator isolates the fixture; external symlink targets are not dependencies.
    # Make a complete fixture-owned copy without changing the official sandbox.
    subprocess.run(['cp','-a','--reflink=auto',str(ROOT/'.lake/packages'),str(dest/'.lake/packages')],check=True)
    if name=='changed-statement':
        f=dest/'Challenge.lean';s=f.read_text();assert s.count('=(n+k+1)/2')==2
        f.write_text(s.replace('=(n+k+1)/2','=(n+k+2)/2',1))
    else:
        f=dest/'Solution.lean';s=f.read_text();old='PrescribedRainbowCycles.Extremal.f_exact.{u,v} hk lengths hℓ';assert s.count(old)==1
        f.write_text(s.replace(old,'by sorry',1))
    proc=subprocess.run(['lake','comparator','--config','comparator.json'],cwd=dest,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (ROOT/'verification'/('control-'+name+'.log')).write_text(proc.stdout)
    print(proc.stdout,flush=True)
    diagnosed=('does not match' in proc.stdout or 'do not match' in proc.stdout) if name=='changed-statement' else ('sorryAx' in proc.stdout)
    results.append({'control':name,'exit_code':proc.returncode,'expected':'reject (exit 1) with statement mismatch or sorryAx diagnostic','passed':proc.returncode==1 and diagnosed,'fixture_source_sha256':{f:hashlib.sha256((dest/f).read_bytes()).hexdigest() for f in ['Challenge.lean','Solution.lean']}})
    print(json.dumps(results[-1]),flush=True)
(ROOT/'verification/controls.json').write_text(json.dumps(results,indent=2)+'\n')
assert all(r['passed'] for r in results),results
