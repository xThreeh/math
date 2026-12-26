"""The libraries that a change can touch, as a JSON list: affected.py [BASE].

A library is checked when one of the files that its statement or its proof imports, directly or not, changed since
BASE. Without BASE, or if the Lean version or Mathlib changed, all of them are checked. If the check itself changed,
one library tries it: the earlier verdicts are still good, and all of them are checked once a month.
With --mathlib LIBRARY it prints the modules of Mathlib that the library imports, to download only those.
"""
import json
import re
import subprocess
import sys
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1]
FOR_ALL = {"lean/lake-manifest.json", "lean/lean-toolchain"}
CHECK = {"lean/comparator/affected.py", "lean/comparator/packages.sh", "lean/comparator/check.sh", "lean/comparator/prepare.sh",
         ".github/workflows/lean.yml"}
SAMPLE = "HamiltonianPaths"  # the fastest one


def closure(modules):
    """The files that the modules would have in this repository, with all they import."""
    files, left = set(), list(modules)
    while left:
        path = LEAN.joinpath(*left.pop().split(".")).with_suffix(".lean")
        if path in files:
            continue
        files.add(path)  # also when it is missing: a deleted file is a change
        if path.exists():
            left += re.findall(r"^(?:public |meta )*import (?:all )?([\w.«»]+)", path.read_text(encoding="utf-8"), re.M)
    return {"lean/" + p.relative_to(LEAN).as_posix() for p in files}


def mathlib(library):
    """The modules of Mathlib that the statement and the proof of a library import."""
    c = json.loads((LEAN / "comparator" / f"{library}.json").read_text(encoding="utf-8"))
    files = [LEAN.parent / f for f in closure([c["challenge_module"], c["solution_module"]])]
    return sorted({m for f in files if f.exists() for m in
                   re.findall(r"^(?:public |meta )*import (?:all )?(Mathlib(?:\.[\w.«»]+)?)\s*$", f.read_text(encoding="utf-8"), re.M)})


def settings(text):
    """What lakefile.toml says for every library: all but the list of libraries."""
    return re.sub(r"^defaultTargets.*\n|^\[\[lean_lib\]\]\n(?:(?!\[).*\n?)*", "", text, flags=re.M).split()


def affected(changed):
    chosen = []
    for config in sorted((LEAN / "comparator").glob("*.json")):
        c = json.loads(config.read_text(encoding="utf-8"))
        files = closure([c["challenge_module"], c["solution_module"]]) | {f"lean/comparator/{config.name}"}
        if changed is None or changed & FOR_ALL or changed & files:
            chosen.append(config.stem)
    return chosen or ([SAMPLE] if changed & CHECK else [])


if __name__ == "__main__":
    if sys.argv[1:2] == ["--mathlib"]:
        print(*mathlib(sys.argv[2]))
        raise SystemExit
    changed = None
    if len(sys.argv) > 1 and sys.argv[1]:
        p = subprocess.run(["git", "diff", "--no-renames", "--name-only", sys.argv[1], "HEAD"], cwd=LEAN.parent, capture_output=True, text=True)
        changed = set(p.stdout.split()) if p.returncode == 0 else None
        if changed and "lean/lakefile.toml" in changed:
            old = subprocess.run(["git", "show", f"{sys.argv[1]}:lean/lakefile.toml"], cwd=LEAN.parent, capture_output=True, text=True)
            if old.returncode or settings(old.stdout) != settings((LEAN / "lakefile.toml").read_text(encoding="utf-8")):
                changed = None
    print(json.dumps(affected(changed)))
