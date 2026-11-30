#!/usr/bin/env python3
"""Recheck source integrity and every transitive axiom dependency in the development."""
from pathlib import Path
import json, re, subprocess, sys
ROOT=Path(__file__).resolve().parent
subprocess.run([sys.executable,'scripts/check-sources.py'],cwd=ROOT,check=True)
result=subprocess.run(['lake','env','lean','-DwarningAsError=true','verification/Audit.lean'],cwd=ROOT,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
(ROOT/'verification/axioms.log').write_text(result.stdout)
print(result.stdout)
if result.returncode: sys.exit(result.returncode)
records=json.loads((ROOT/'verification/DECLARATIONS.json').read_text())
assert len(records)==953, len(records)
base=[r for r in records if r['module']!='Solution']
assert len(base)==945
allowed={'propext','Quot.sound','Classical.choice'}
for r in records:
    assert r['kind']!='axiom',r['name']
    assert set(r['axioms'])<=allowed,(r['name'],r['axioms'])
    if r['kind']=='theorem': assert r['has_value'],r['name']
config=json.loads((ROOT/'comparator.json').read_text())
by_name={r['name']:r for r in records}
for name in config['theorem_names']:
    assert by_name[name]['kind']=='theorem' and by_name[name]['has_value']
goals=['rainbowMatchingGoal','globalTrianglePackingGoal','boundedDefectBridgeGoal','componentwiseUpperBoundGoal','globalUpperBoundGoal']
for n in goals: assert by_name['PrescribedRainbowCycles.'+n]['kind']=='theorem'
print('PASS: 945 preserved project declarations + 8 proved Registry wrappers; allowed transitive axioms only.')
print('One compiler-generated partial executable helper is retained from the baseline; it is not a mathematical axiom.')
