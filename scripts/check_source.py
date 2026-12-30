"""Check the upstream extract, project inventory, and Lean source hygiene."""
import hashlib
from pathlib import Path
import re
import subprocess
import sys

def require(ok, message):
    if not ok:
        raise SystemExit(message)

def git(*args):
    return subprocess.check_output(["git", *args], text=True)

files = git("ls-files", "-z").split("\0")[:-1]
listed = [line.split("  ", 1)[1] for line in Path("SHA256SUMS").read_text().splitlines()]
require(sorted(listed + ["SHA256SUMS"]) == sorted(files), "Incomplete checksum inventory")
sources = sorted(Path("Camp").rglob("*.lean"))
require(len(sources) == 11 and {str(p) for p in sources} ==
        {n for n in files if n.endswith(".lean")}, "Unexpected Lean source inventory")
for p in sources:
    require(not re.search(r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b",
                          p.read_text()), f"Forbidden token in {p}")

upstream = Path(sys.argv[1]).read_bytes()
require(hashlib.sha256(upstream).hexdigest() ==
        "0ba7ba6dd738091685882da61317fdf066c7dc322481e9ba02803da89c9a013d", "Upstream digest mismatch")
start = upstream.index(b"/-- An axis-parallel")
stop = upstream.index(b"\n/-- The highlighted conjecture")
definitions = upstream[start:stop]
setup = Path("Camp/Setup.lean").read_bytes()
require(setup == upstream[:upstream.index(b"module\n")] +
        b"import Mathlib\nnamespace Erdos769\n\n\n\n" + definitions + b"end Erdos769\n",
        "Upstream definition mismatch")
goal = upstream.split(b"theorem erdos_769.variants.growth_rate :\n    ")[1].split(b" := by")[0]
criterion = Path("Camp/Criterion.lean").read_bytes()
lhs = criterion.split(b"theorem growth_iff_escape :\n    (")[1].split(") ↔".encode())[0]
require(goal == lhs, "Growth proposition mismatch")
print("Upstream definitions and growth proposition match exactly")
