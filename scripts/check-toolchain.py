#!/usr/bin/env python3
"""Require the selected release's real bundled kernels and record their hashes."""
from pathlib import Path
import hashlib,json,os,platform,subprocess
root=Path(__file__).resolve().parents[1]
prefix=Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip()).resolve()
tools={}
for name in ['lean','lake','leanexport','leanchecker','nanoda_bin','con-ron']:
    p=prefix/'bin'/name
    assert p.is_file() and not p.is_symlink() and os.access(p,os.X_OK),str(p)
    tools[name]={'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'bytes':p.stat().st_size}
report={'lean_version':subprocess.check_output(['lean','--version'],text=True).strip(),'architecture':platform.machine(),'toolchain':(root/'lean-toolchain').read_text().strip(),'tools':tools}
(root/'verification/toolchain.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
