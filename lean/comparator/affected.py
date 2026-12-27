"""The libraries that a change can touch, as a JSON list for GitHub: affected.py [BASE [ACCEPTED]].

A library is checked when one of the files that its statement or its proof imports, directly or not, changed since
BASE. Without BASE, or if the Lean version or Mathlib changed, all of them are checked. Each library has a version,
made from all those files: the file ACCEPTED has the names of the jobs that GitHub accepted, and the same version is not
checked twice. If the check itself changed, one library tries it: the earlier verdicts are still good, and all of them
are checked once a month. Every library that changed is checked next to an altered copy of its statement, from
altered.tsv, which has to be rejected. When all of them are checked, one altered copy is enough.
With --alter LIBRARY it writes that copy in the place of the statement.
With --config and --challenge LIBRARY it prints where its settings and its statement are.
With --mathlib LIBRARY it prints the modules of Mathlib that the library imports, to download only those.
"""
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
FOR_ALL = {"lake-manifest.json", "lean-toolchain"}
CHECK = {"lean/comparator/affected.py", "lean/comparator/check.sh", "lean/comparator/prepare.sh", "lean/comparator/accepted.sh",
         ".github/workflows/lean.yml"}
SAMPLE = "HamiltonianPaths"  # the fastest one


def libraries():
    """The folder and the globs of each library of lakefile.toml: each paper keeps its own in preprints/<paper>/lean."""
    out = []
    for block in re.split(r"(?m)^(?=\[\[)", (ROOT / "lakefile.toml").read_text(encoding="utf-8"))[1:]:
        if block.startswith("[[lean_lib]]"):
            src = re.search(r'^srcDir = "([^"]*)"', block, re.M)
            out.append((src[1] if src else ".", re.findall(r'"([^"]+)"', re.search(r"^globs = (.*)$", block, re.M)[1])))
    return out


def place(module, libs):
    """The file of a module of this repository, or nothing for Mathlib and Lean."""
    for src, globs in libs:
        for g in globs:
            if module == g or (g.endswith(".+") and module.startswith(g[:-1])):
                return ROOT / src / Path(*module.split(".")).with_suffix(".lean")
    return None


def closure(modules):
    """The files of the modules in this repository, with all they import."""
    libs, files, left = libraries(), set(), list(modules)
    while left:
        path = place(left.pop(), libs)
        if path is None or path in files:
            continue
        files.add(path)  # also when it is missing: a deleted file is a change
        if path.exists():
            left += re.findall(r"^(?:public |meta )*import (?:all )?([\w.«»]+)", path.read_text(encoding="utf-8"), re.M)
    return {p.relative_to(ROOT).as_posix() for p in files}


def configs():
    """The settings of Comparator of each statement, in the folder of its paper."""
    return {p.stem: p for p in sorted(ROOT.glob("preprints/*/lean/comparator/*.json"))}


def config(name):
    return configs()[name]


def challenge(name):
    """The file of the statement: the module that the settings name, in the folder of its paper."""
    c = json.loads(config(name).read_text(encoding="utf-8"))
    return place(c["challenge_module"], libraries())


def mathlib(library):
    """The modules of Mathlib that the statement and the proof of a library import."""
    c = json.loads(config(library).read_text(encoding="utf-8"))
    files = [ROOT / f for f in closure([c["challenge_module"], c["solution_module"]])]
    return sorted({m for f in files if f.exists() for m in
                   re.findall(r"^(?:public |meta )*import (?:all )?(Mathlib(?:\.[\w.«»]+)?)\s*$", f.read_text(encoding="utf-8"), re.M)})


def settings(text):
    """What lakefile.toml says for every library: all but the list of libraries and programs."""
    return re.sub(r"^defaultTargets.*\n|^\[\[lean_(?:lib|exe)\]\]\n(?:(?!\[).*\n?)*", "", text, flags=re.M).split()


def files_of(name):
    """The files that decide the verdict of a library, besides the versions of Lean and Mathlib."""
    c = json.loads(config(name).read_text(encoding="utf-8"))
    return closure([c["challenge_module"], c["solution_module"]]) | {config(name).relative_to(ROOT).as_posix()}


def version(name):
    """The same version means the same files, the same settings of lakefile.toml and the same Lean and Mathlib."""
    h = hashlib.sha256(" ".join(settings((ROOT / "lakefile.toml").read_text(encoding="utf-8"))).encode())
    for f in sorted(files_of(name) | FOR_ALL):
        path = ROOT / f
        h.update(f.encode() + b"\0" + (hashlib.sha256(path.read_bytes()).digest() if path.exists() else b"missing"))
    return h.hexdigest()[:16]


def change(name):
    """The text of the statement that changes in the altered copy, and what it becomes."""
    rows = [r.split("\t") for r in (ROOT / "lean" / "comparator" / "altered.tsv").read_text(encoding="utf-8").splitlines()]
    return next((old, new) for library, old, new in rows if library == name)


def altered(name):
    return "altered-" + hashlib.sha256("\t".join((version(name), *change(name))).encode()).hexdigest()[:16]


def affected(changed, accepted=frozenset()):
    chosen = []
    for name in sorted(configs()):
        if changed is None or changed & FOR_ALL or changed & files_of(name):
            chosen.append({"library": name, "version": version(name)})
    everything = changed is None or bool(changed & FOR_ALL)  # then one altered copy is enough: the statements are the same
    chosen += [{"library": c["library"], "version": altered(c["library"])} for c in chosen
               if c["library"] == SAMPLE or not everything or changed and changed & files_of(c["library"])]
    chosen = [c for c in chosen if f"{c['library']} {c['version']}" not in accepted]
    if not chosen and changed is not None and changed & CHECK:
        chosen = [{"library": SAMPLE, "version": version(SAMPLE)}, {"library": SAMPLE, "version": altered(SAMPLE)}]
    return chosen


if __name__ == "__main__":
    if sys.argv[1:2] == ["--mathlib"]:
        print(*mathlib(sys.argv[2]))
        raise SystemExit
    if sys.argv[1:2] == ["--config"]:
        print(config(sys.argv[2]).relative_to(ROOT).as_posix())
        raise SystemExit
    if sys.argv[1:2] == ["--challenge"]:
        print(challenge(sys.argv[2]).relative_to(ROOT).as_posix())
        raise SystemExit
    if sys.argv[1:2] == ["--alter"]:
        (old, new), path = change(sys.argv[2]), challenge(sys.argv[2])
        text = path.read_text(encoding="utf-8")
        if old not in text or old == new:
            raise SystemExit(f"altered.tsv: the statement of {sys.argv[2]} does not have that text")
        path.write_text(text.replace(old, new), encoding="utf-8", newline="\n")
        raise SystemExit
    changed = None
    if len(sys.argv) > 1 and sys.argv[1]:
        p = subprocess.run(["git", "diff", "--no-renames", "--name-only", sys.argv[1], "HEAD"], cwd=ROOT, capture_output=True, text=True)
        changed = set(p.stdout.split()) if p.returncode == 0 else None
        if changed and "lakefile.toml" in changed:
            old = subprocess.run(["git", "show", f"{sys.argv[1]}:lakefile.toml"], cwd=ROOT, capture_output=True, text=True)
            if old.returncode or settings(old.stdout) != settings((ROOT / "lakefile.toml").read_text(encoding="utf-8")):
                changed = None
    done = set(Path(sys.argv[2]).read_text(encoding="utf-8").splitlines()[1:]) if changed is not None and len(sys.argv) > 2 else set()
    print(json.dumps(affected(changed, done)))
