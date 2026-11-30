#!/usr/bin/env python3
"""Check reversible migration, independent statements, holes, and pinned hashes."""
from pathlib import Path
import hashlib, json, re

ROOT = Path(__file__).resolve().parents[1]
manifest = json.loads((ROOT/'verification/MIGRATION.json').read_text())
reverse = {v:k for k,v in manifest['mapping'].items()}

def strip_comments(s):
    out, i, depth = [], 0, 0
    while i < len(s):
        if s.startswith('/-',i): depth+=1; i+=2
        elif depth and s.startswith('-/',i): depth-=1; i+=2; out.append(' ')
        elif depth: i+=1
        elif s.startswith('--',i):
            end=s.find('\n',i); i=len(s) if end<0 else end
        else: out.append(s[i]); i+=1
    assert depth==0, 'Unclosed comment'
    return ''.join(out)

named=0
for rec in manifest['modules']:
    old=(ROOT/'verification/baseline'/(rec['original']+'.txt')).read_bytes()
    assert hashlib.sha256(old).hexdigest()==rec['sha256'], rec['original']
    new=(ROOT/rec['staging']).read_text()
    assert new.count(rec['note'])==1
    recovered=new.replace(rec['note'],'',1)
    recovered=re.sub(r'^(public import|import all|import) ([\w.]+)[ \t]*$',lambda m:m[1]+' '+reverse.get(m[2],m[2]),recovered,flags=re.M)
    assert recovered.encode()==old, 'Non-mechanical change: '+rec['staging']
    code=strip_comments(new)
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|ofReduceBool|sorryAx|implemented_by|extern)\b',code), rec['staging']
    named+=len(re.findall(r'^(?:@\[[^]]+\]\s*)?(?:theorem|lemma)\s+',code,re.M))
assert len(manifest['modules'])==17 and named==209, (len(manifest['modules']),named)
config=json.loads((ROOT/'comparator.json').read_text())
required={'challenge_module','solution_module','theorem_names','permitted_axioms'}
assert required<=config.keys()<=required|{'definition_names','enable_nanoda'}
assert config['challenge_module']=='Challenge' and config['solution_module']=='Solution'
assert config['definition_names']==[]
assert config['theorem_names'][-1]=='PrescribedRainbowCycles.Extremal.forcing_exists'
assert set(config['permitted_axioms'])=={'propext','Quot.sound','Classical.choice'}
challenge=strip_comments((ROOT/'Challenge.lean').read_text())
imports=re.findall(r'^(?:public )?import (\S+)',challenge,re.M)
assert imports and all(i.startswith('Mathlib.') for i in imports)
assert 'Solution' not in challenge and 'PrescribedRainbowCycles.' not in ' '.join(imports)
assert len(challenge.encode())<=100*1024 and len(challenge.splitlines())<=1000
assert re.findall(r'\b(sorry|admit|axiom|sorryAx|native_decide|unsafe|ofReduceBool)\b',challenge)==['sorry']*8
assert len(re.findall(r':= by sorry\b',challenge))==len(config['theorem_names'])-1==8
solution=strip_comments((ROOT/'Solution.lean').read_text())
assert not re.search(r'\b(Challenge|sorry|admit|axiom|sorryAx|native_decide|unsafe|ofReduceBool)\b',solution)
assert re.findall(r'^theorem (\w+)',solution,re.M)==[n.rsplit('.',1)[1] for n in config['theorem_names'] if n.startswith('RainbowOddCyclesRegistry.')]
for source in [ROOT/'Challenge.lean',ROOT/'Solution.lean',*sorted((ROOT/'PrescribedRainbowCycles').glob('*.lean')),*sorted((ROOT/'verification').glob('*.lean'))]:
    text=source.read_text(); assert text.startswith('module\n') and len(text.splitlines())<=10000, source.name
for line in (ROOT/'verification/source-sha256.txt').read_text().splitlines():
    digest,path=line.split('  ',1)
    assert hashlib.sha256((ROOT/path).read_bytes()).hexdigest()==digest,path
print('PASS: 17 modules / 209 named theorem-lemma declarations preserved by reversible migration.')
print('PASS: independent Mathlib-only Challenge; 8 deliberate statement holes; proof development has no holes.')
print('PASS: source SHA-256 manifest and Comparator input shape.')
