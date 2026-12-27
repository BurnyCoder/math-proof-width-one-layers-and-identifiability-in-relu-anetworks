"""Check the inventory of lean4export 3.1 files. Nanoda checks proof terms."""
import json
from pathlib import Path
import sys

config, stream = map(Path, sys.argv[1:])
targets = set(json.loads(config.read_text())["pp_declars"])
names = {0: ""}
found, axioms, original = set(), set(), set()
with stream.open() as rows:
    for line in rows:
        rec = json.loads(line)
        if "in" in rec:
            part = rec.get("str", rec.get("num"))
            prefix = names[part["pre"]]
            label = part["str"] if "str" in part else str(part["i"])
            names[rec["in"]] = (prefix + "." if prefix else "") + label
        for kind in ("def", "thm", "axiom", "opaque"):
            if kind not in rec:
                continue
            data = rec[kind]
            name = names[data["name"]]
            if kind == "axiom":
                axioms.add(name)
            if kind == "thm" and "value" in data and name in targets:
                found.add(name)
            if name.startswith("WidthOne.") or ".WidthOne." in name:
                original.add((kind, name))
if not targets or found != targets:
    raise SystemExit(f"Missing theorem bodies or no targets: {sorted(targets - found)}")
if axioms != {"propext", "Classical.choice", "Quot.sound"}:
    raise SystemExit(f"Unexpected axiom set: {sorted(axioms)}")
print(f"Found all {len(found)} requested theorem bodies and exactly three permitted axioms.")
if config.stem == "alternative":
    # qRealize contains a proof that realization respects symmetry. Its basic
    # lemmas are shared. The independent proof must avoid the original solution.
    shared = {
        "Change.pos", "Layer.Rel.act", "Layer.Rel.aff", "R_scale",
        "Related.eq_1", "Related.eq_2", "invariant", "qRealize._proof_3",
        "realize.eq_2", "related_realize", "symmetry._proof_2",
        "unchanged._proof_1", "unchanged_apply"
    }
    extra = {name for kind, name in original if kind == "thm"} - {
        "WidthOne." + name for name in shared
    }
    if extra:
        raise SystemExit(f"Unexpected original theorem dependencies: {sorted(extra)}")
    print("Original project definitions and theorems in the alternative export:")
    for kind, name in sorted(original):
        print(f"  {kind} {name}")
