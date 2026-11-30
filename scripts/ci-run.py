#!/usr/bin/env python3
"""Run one actual CI check, preserving streamed output and its raw exit status."""
from pathlib import Path
import datetime, hashlib, json, os, platform, subprocess, sys, time
ROOT=Path(__file__).resolve().parents[1]
tag,cmd=sys.argv[1],sys.argv[2:]
assert tag.replace('-','').isalnum() and cmd
out=ROOT/'verification/ci';out.mkdir(parents=True,exist_ok=True)
start=time.monotonic()
record={'check':tag,'command':cmd,'commit':os.environ.get('GITHUB_SHA'),'run_id':os.environ.get('GITHUB_RUN_ID'),'run_attempt':os.environ.get('GITHUB_RUN_ATTEMPT'),'job':os.environ.get('GITHUB_JOB'),'architecture':platform.machine(),'started_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'input_manifest_sha256':hashlib.sha256((ROOT/'verification/source-sha256.txt').read_bytes()).hexdigest()}
print('CI_CHECK_BEGIN '+tag,flush=True)
with (out/(tag+'.log')).open('w') as log:
    proc=subprocess.Popen(cmd,cwd=ROOT,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,bufsize=1)
    for line in proc.stdout:
        log.write(line);log.flush();print(line,end='',flush=True)
    code=proc.wait()
record.update(exit_code=code,seconds=round(time.monotonic()-start,3),finished_at_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
(out/(tag+'.json')).write_text(json.dumps(record,indent=2)+'\n')
print('CI_CHECK_RESULT '+json.dumps(record,separators=(',',':')),flush=True)
sys.exit(code if code>=0 else 128-code)
