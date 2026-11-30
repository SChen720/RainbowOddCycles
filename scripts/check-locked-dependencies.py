#!/usr/bin/env python3
"""Fail if a fetched dependency differs from the committed Lake lockfile."""
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
manifest = json.loads((ROOT / "lake-manifest.json").read_text())
for package in manifest["packages"]:
    assert package["type"] == "git", package["name"]
    assert re.fullmatch(r"[0-9a-f]{40}", package["rev"]), package["name"]
    directory = ROOT / manifest["packagesDir"] / package["name"]
    def git(*args):
        return subprocess.check_output(["git", "-C", str(directory), *args], text=True).strip()
    actual = git("rev-parse", "HEAD")
    if actual != package["rev"]:
        raise RuntimeError(f"{package['name']}: expected {package['rev']}, got {actual}")
    if git("status", "--porcelain", "--untracked-files=no"):
        raise RuntimeError(f"Modified dependency sources: {package['name']}")
    print(f"{package['name']}: {actual} (clean)")
assert (ROOT/"lean-toolchain").read_bytes() == (ROOT/".lake/packages/mathlib/lean-toolchain").read_bytes()
