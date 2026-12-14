"""Verify the frozen study and optionally render its local comparison pages."""
import argparse
import hashlib
import json
import re
import subprocess
import tomllib
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EVIDENCE = ROOT / "evidence"
CACHE = ROOT / ".cache"
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def restore(row):
    # The readers saw declarations stripped of comments and empty lines.
    text = re.sub(r"/-.*?-/", "", row["snippet"], flags=re.S)
    lines = [line.split("--")[0].rstrip() for line in text.splitlines()]
    lines = [line for line in lines if line.strip()]
    for decl in row["decls"]:
        size = decl["sourceLines"]
        src = "\n".join(lines[:size])
        del lines[:size]
        check(src.startswith(decl["sig"]), decl["name"])
        decl["src"] = src
        decl["body"] = src[len(src) - decl["chars"]:]
        check(set(decl.get("ax", decl.get("axioms"))) <= AXIOMS, decl["name"])
    check(not lines, row["w"])


def validate(row, task, signature):
    label = f"{row['w']}/{row['i']}"
    check(row["check"] == {"exit": 0, "diagnosticBytes": 0}, label)
    check(digest(row["snippet"]) == row["sha"], label)
    decls = row["decls"]
    check(decls[-1]["name"] == task["n"] and decls[-1]["sig"] == signature, label)
    check(all(d["sig"].startswith("private ") for d in decls[:-1]), label)
    check(not any(re.search(r"\b(sorry|admit|axiom|sorryAx|native_decide)\b", d["src"])
                  for d in decls), label)
    check(len(decls) == row["count"] + 1 and sum(d["hb"] for d in decls) == row["hb"], label)
    check(len(row["chains"]) == row["calcs"], label)
    check(sum(len(c["steps"]) for c in row["chains"]) == row["steps"], label)
    for chain in row["chains"]:
        check(chain["src"] in row["snippet"], label)
    for phase in ("1", "2"):
        marks = row["a" + phase]
        check(len(marks) == 2 and sum(x[0] for x in marks) == row["grade" + phase], label)
    trials = row["attempts"]
    check(len(trials) == row["tests"] <= 6, label)
    check(sum(bool(p["code"]) for p in trials) == row["fails"], label)
    for trial in trials:
        check(digest(trial.get("text", row["snippet"])) == trial["sha"], label)
    if row["w"] != "orig":
        check(any(p["sha"] == row["sha"] and p["code"] == 0 and p["stage"] == "final"
                  for p in trials), label)


def assemble(base, task, row):
    path = Path("Papers/arxiv_2602_10589") / (task["m"] + ".lean")
    lines = (base / path).read_text(encoding="utf-8").splitlines(keepends=True)
    proof = row["snippet"]
    target = re.search(r"^(?:private )?(?:theorem|lemma) " + re.escape(task["n"]) + r"\b",
                       proof, re.M).start()
    # Keep the target's docstring attached to it, after any new helpers.
    module = ("".join(lines[:task["start"]]) + proof[:target]
              + "".join(lines[task["start"]:task["a"]]) + proof[target:].rstrip()
              + "\n" + "".join(lines[task["b"]:]))
    check(digest(module) == row["full"], (row["w"], row["i"], path))
    return path, module


def recheck(base, cwd, path):
    # Use a prebuilt import closure. Do not load or execute any Lake project.
    def flags(options, prefix=""):
        for key, value in options.items():
            name = prefix + key
            if isinstance(value, dict):
                yield from flags(value, name + ".")
            else:
                yield f"-D{name}={str(value).lower()}"

    config = tomllib.loads((base / "lakefile.toml").read_text(encoding="utf-8"))
    version = (base / "lean-toolchain").read_text().strip().split(":v")[-1]
    actual = subprocess.check_output(["lean", "--version"], cwd=cwd, text=True)
    check(f"version {version}," in actual, actual)
    subprocess.run(["lean", "-j1", *flags(config["leanOptions"]), str(path)], cwd=cwd, check=True)


def render(number, data):
    filename = f"round-{number}.html"
    page = (ROOT / "viewer" / filename).read_text(encoding="utf-8")
    check(page.count("%%DATA%%") == 1, filename)
    payload = json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("<", r"\u003c")
    CACHE.mkdir(exist_ok=True)
    (CACHE / filename).write_text(page.replace("%%DATA%%", payload), encoding="utf-8")


def summarize(number, data):
    groups = defaultdict(list)
    for row in data["rows"]:
        groups[(row.get("m", ""), row["g"])].append(row)
    print(f"Round {number} | n  tests  helpers  main-lines  calc  raw-hb  first  after")
    for key, rows in groups.items():
        sums = [sum(r[k] for r in rows) for k in
                ("tests", "count", "main", "calcs", "hb", "grade1", "grade2")]
        print(*key, len(rows), *sums)
    if number == 3:
        for (_, guide), rows in groups.items():
            print(guide, *(f"Q{i}=" + "".join(r["loc"] for r in rows if r["i"] == i)
                           for i in (5, 6, 7)))
        for key in ("global", "local"):
            votes = [x[key]["B″LC"] - x[key]["B″C"] for x in data["reviews"]]
            print(key, "LC/tie/C", sum(v < 0 for v in votes), votes.count(0), sum(v > 0 for v in votes))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--html", action="store_true", help="render all three pages in .cache")
    parser.add_argument("--upstream", type=Path, help="local arxiv/2602.10589 source directory")
    parser.add_argument("--module", nargs=2, metavar=("CONTEXT", "Q"), help="export one full module")
    parser.add_argument("--recheck", action="store_true", help="check exported module with lean on PATH")
    args = parser.parse_args()
    if args.recheck and not args.module:
        parser.error("--recheck requires --module")
    if args.module and not args.upstream:
        parser.error("--module requires --upstream")
    pin = read(EVIDENCE / "upstream.json")
    if args.upstream:
        for path, sha in pin["sources"].items():
            check(hashlib.sha256((args.upstream / path).read_bytes()).hexdigest() == sha, path)
    records = {}
    for n, expected in enumerate((72, 96, 60), 1):
        folder = EVIDENCE / f"round-{n}"
        data = read(folder / "design.json")
        check(data["ref"] == pin["commit"], folder)
        if n == 1:
            tasks = data["tasks"]
        rows = []
        for name in data["contexts"]:
            batch = read(folder / (name + ".json"))
            check(sorted(str(r["i"]) for r in batch) == sorted(data["tasks"]), name)
            for row in batch:
                i = row["i"]
                key = (name, i)
                check(row["w"] == name and key not in records, key)
                task = data["tasks"][str(i)]
                check(task == tasks[str(i)], key)
                restore(row)
                records[key] = row
                validate(row, task, records["orig", i]["decls"][-1]["sig"])
                if args.upstream:
                    assemble(args.upstream, task, row)
            rows.extend(batch)
        check(len(rows) == expected, folder)
        data["rows"] = rows
        if n == 2:
            data["orig"] = [dict(records["orig", i], success=1) for i in range(1, 9)]
        if n == 3:
            for item in data["hist"]:
                earlier = records[item["w"], item["i"]]
                check(earlier["sha"] == item["sha"] and earlier["m"] == "Regenerate", item["w"])
                item.update(earlier)
            check(len(data["hist"]) == 20 and len(data["reviews"]) == 30, folder)
            for row in rows + data["hist"]:
                check([r["code"] for r in row["locate"]] == [row["loc"]] * 2, row["w"])
                check(row["where"] in {d["name"] for d in row["decls"]}, row["w"])
        summarize(n, data)
        if args.html:
            render(n, data)
    print("Verified 220 finals, 8 originals and", sum(x["tests"] for x in records.values()), "attempts")
    if args.module:
        name, q = args.module
        path, module = assemble(args.upstream, tasks[q], records[name, int(q)])
        target = CACHE / name / q / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(module.encode())
        print(target)
        if args.recheck:
            recheck(args.upstream, CACHE / name / q, path)


if __name__ == "__main__":
    main()
