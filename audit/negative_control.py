"""Make a single ill-typed change to a temporary copy and require rejection."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

checker, config, export = sys.argv[1:]
target = "WidthOne.neg_conjecture_one_part_two"
names = {0: ""}
changes = 0
with tempfile.TemporaryFile(mode="w+t", encoding="utf-8") as control:
    with Path(export).open(encoding="utf-8") as src:
        for line in src:
            rec = json.loads(line)
            if "in" in rec:
                part = rec.get("str", rec.get("num"))
                prefix = names[part["pre"]]
                label = part["str"] if "str" in part else str(part["i"])
                names[rec["in"]] = (prefix + "." if prefix else "") + label
            if rec.get("ie") == 0 and "sort" not in rec:
                raise SystemExit("Expected the first exported expression to be a sort.")
            if "thm" in rec and names[rec["thm"]["name"]] == target:
                rec["thm"]["value"] = 0
                line = json.dumps(rec) + "\n"
                changes += 1
            control.write(line)
    if changes != 1:
        raise SystemExit(f"Expected to replace one proof, found {changes}.")
    control.seek(0)
    result = subprocess.run([checker, config], stdin=control, capture_output=True, text=True)
    # This diagnostic is specific to the pinned Nanoda revision.
    if result.returncode == 0 or "assertion failed: self.def_eq(u, v)" not in result.stderr:
        raise SystemExit("Control did not give the expected type error. " + result.stderr[:400])
    print(f"Negative control passed. Nanoda rejected the substituted sort in {target}.")
