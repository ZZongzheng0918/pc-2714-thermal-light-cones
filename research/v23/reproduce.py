"""Verify the research bundle, audit theorem names and reproduce numerical checks."""
import argparse
import hashlib
import importlib.util
import os
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--challenge", type=Path, help="Authorized local Challenge.lean for this release")
p.add_argument("--lean", action="store_true", help="Recompile with matching Lean and LEAN_PATH")
p.add_argument("--tex", action="store_true", help="Rebuild the paper in tmp/rebuild")
p.add_argument("--skip-numeric", action="store_true")
a = p.parse_args()
if a.lean and not a.challenge:
    p.error("--lean requires --challenge")
lines = (root/"SHA256SUMS").read_text(encoding="utf8").splitlines()
for line in lines:
    expected,name = line.split("  ",1)
    if hashlib.sha256((root/name).read_bytes()).hexdigest()!=expected:
        raise RuntimeError("Digest mismatch for "+name)
print("Verified",len(lines),"file digests",flush=True)
spec = importlib.util.spec_from_file_location("build",root.parents[1]/"formal"/"assemble.py")
build = importlib.util.module_from_spec(spec)
spec.loader.exec_module(build)
import re
names = []
for part in build.PARTS:
    ns = []
    for line in (root.parents[1]/"formal"/"src"/part).read_text(encoding="utf8").splitlines():
        if line.startswith("namespace "):
            ns.append(line.split()[1])
        elif line.startswith("end ") and ns and line.split()[1]==ns[-1]:
            ns.pop()
        elif re.match(r"^(?:@\[[^]]+\] )?theorem (\S+)",line):
            name = line.split("theorem ",1)[1].split()[0]
            names.append(".".join(ns+[name]))
    if ns:
        raise ValueError(part)
if len(names)!=1056 or len(set(names))!=1056:
    raise ValueError("Theorem count mismatch")
build.audit_log((root.parents[1]/"formal"/"records"/"lean.txt").read_text(encoding="utf8"),names)
if a.challenge:
    cmd = [sys.executable,"-I","-B",str(root.parents[1]/"formal"/"assemble.py"),
           str(a.challenge.resolve()),"--record"]
    if a.lean:
        cmd.append("--check")
    subprocess.run(cmd,check=True)
if not a.skip_numeric:
    for name in ["channels.py","current.py","echo.py","flag.py","frequency.py","kyfan.py","levels.py","pinching.py","profile.py","quench.py","replica.py","reset.py","spectrum.py","audit.py"]:
        subprocess.run([sys.executable,"-I","-B",str(root/"checks"/name)],check=True)
if a.tex:
    target=root/"tmp"/"rebuild"
    target.mkdir(exist_ok=True,parents=True)
    path=target/"main.tex"
    path.write_bytes((root/"src"/"main.tex").read_bytes())
    for _ in range(2):
        subprocess.run(["pdflatex","-interaction=nonstopmode","-halt-on-error","main.tex"],
                       cwd=str(target),check=True)
print("Requested checks passed.")
