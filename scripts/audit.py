"""Run #print axioms for each named theorem and lemma in this release."""
from pathlib import Path
import re
import subprocess

sources = sorted(Path("Camp").glob("*.lean"))
names = ["Erdos769." + name for p in sources
         for name in re.findall(r"^(?:lemma|theorem) (\S+)", p.read_text(), re.M)]
if len(set(names)) != 59 or len(names) != 59:
    raise SystemExit("Unexpected declaration inventory")
commands = [f"import Camp.{p.stem}" for p in sources] + [f"#print axioms {n}" for n in names]
result = subprocess.run(["lake", "env", "lean", "--stdin"], text=True, capture_output=True,
                        input="\n".join(commands) + "\n")
print(result.stdout, end="")
if result.returncode or result.stderr:
    raise SystemExit(result.stderr or "Audit elaboration failed")
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = []
for line in result.stdout.splitlines():
    match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)", line)
    if not match or (match[2] and not set(match[2].split(", ")) <= allowed):
        raise SystemExit("Unexpected audit output: " + line)
    seen.append(match[1])
if sorted(seen) != sorted(names):
    raise SystemExit("Incomplete audit")
print(f"Passed axiom audit for {len(names)} declarations")
