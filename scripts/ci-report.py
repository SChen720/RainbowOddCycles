#!/usr/bin/env python3
"""Summarize actual checks for one job; never call this Registry verification."""
from pathlib import Path
import hashlib,json,os
ROOT=Path(__file__).resolve().parents[1]
out=ROOT/'verification/ci';out.mkdir(parents=True,exist_ok=True)
checks=[json.loads(p.read_text()) for p in sorted(out.glob('*.json'))]
reports={}
for name in ['independent-results.json','canonical-results.json','canonical-failure.json','metadata-result.json','official-policy-results.json','controls.json']:
    path=ROOT/'verification'/name
    if path.exists():reports[name]=json.loads(path.read_text())
result={'commit':os.environ.get('GITHUB_SHA'),'run_id':os.environ.get('GITHUB_RUN_ID'),'job':os.environ.get('GITHUB_JOB'),'input_manifest_sha256':hashlib.sha256((ROOT/'verification/source-sha256.txt').read_bytes()).hexdigest(),'checks':checks,'reports':reports,'verification_authority':'Repository CI compatibility verification; NOT Palomar server protected verification or acceptance.','official_palomar_submission_performed':False}
(ROOT/'verification/CI_RESULTS.json').write_text(json.dumps(result,indent=2)+'\n')
print('CI_SUMMARY_JSON '+json.dumps(result,separators=(',',':')))
