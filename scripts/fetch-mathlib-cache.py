#!/usr/bin/env python3
"""Download official dependency caches for exactly the imported Mathlib modules."""
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
modules = sorted({module for source in list(ROOT.glob("*.lean")) + list((ROOT/"PrescribedRainbowCycles").glob("*.lean"))
                  for module in re.findall(r"^(?:public )?import (Mathlib\.[\w.]+)$",
                                           source.read_text(), re.MULTILINE)})
if not modules:
    raise RuntimeError("No Mathlib imports found")
print("Fetching official cache for:", *modules, sep="\n", flush=True)
subprocess.run(["lake", "exe", "cache", "--cache-from=master", "get", *modules],
               cwd=ROOT, check=True)
