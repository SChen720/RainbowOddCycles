#!/usr/bin/env python3
"""Fetch the immutable public Palomar tooling used in this rehearsal."""
from pathlib import Path
import json, subprocess
ROOT=Path(__file__).resolve().parents[1]
pin=json.loads((ROOT/'verification/policy/PINS.json').read_text())['submission']
target=ROOT/'.lake/palomar-policy'
if not target.exists():
    target.parent.mkdir(exist_ok=True)
    subprocess.run(['git','clone','--no-checkout',pin['url'],str(target)],check=True)
    subprocess.run(['git','checkout','--detach',pin['commit']],cwd=target,check=True)
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=target,text=True).strip()==pin['commit']
assert not subprocess.check_output(['git','status','--porcelain','--untracked-files=no'],cwd=target,text=True).strip()
print(target)
