"""Recompute every packet manifest in isolation and check negative controls."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

def run(script, *args, expected=0):
    p = subprocess.run([sys.executable, "-I", "-W", "error", str(script), *args],
                       capture_output=True, text=True, timeout=120)
    if p.returncode != expected or p.stderr:
        raise SystemExit(f"{script.name} failed ({p.returncode})\n{p.stdout}{p.stderr}")
    return p.stdout.splitlines()

def verify(packet, tags):
    root = Path("packets") / packet
    manifest = json.loads((root / "constants.json").read_text())
    with tempfile.TemporaryDirectory() as tmp:
        script = Path(shutil.copy(root / manifest["script"], tmp))
        out = Path(tmp) / "constants.json"
        if packet == "compute":
            result = run(script, "--emit-constants", str(out))
            marker = "ALL_CHECKS_PASSED"
        else:
            result = run(script, "--constants")
            marker = "PASS"
            fault = run(script, "--fault", expected=10)
            if fault != tags:
                raise SystemExit(f"{packet}: unexpected negative control {fault}")
        if result[-1:] != [marker] or json.loads(out.read_text()) != manifest:
            raise SystemExit(f"{packet}: replay or manifest mismatch")
        controls = run(script, "--self-test")
        if (len(controls) != len(tags) + 1 or controls[-1] != "CONTROL_OK" or
                any(not line.startswith(tag) for line, tag in zip(controls, tags))):
            raise SystemExit(f"{packet}: faulty controls {controls}")
        print(f"{packet} passed (constants={len(manifest['constants'])}, faults caught and restored={len(tags)})")

verify("prime", ["VIOLATION: log factorial lower bound"])
verify("periods", ["VIOLATION: uncovered numerator 3 at p=5"])
verify("compute", ["VIOLATION:" + tag + ":" for tag in (
    "piercing_d4_L5_lb", "piercing_d4_L5_validity", "d3_L43_count",
    "prime_annih_p101", "legendre_rational", "hiding_mask")])
