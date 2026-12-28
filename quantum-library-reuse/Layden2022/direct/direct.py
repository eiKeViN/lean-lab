"""Replay the direct-import comparison on a shared Mathlib toolchain.
Run under lake env from the specified Mathlib checkout. Requires Python 3.10+.
Example: lake env python3 direct.py Q /path/to/qatlib /path/to/physlib
         lake env python3 direct.py F /path/to/fqfp /path/to/TauCeti
"""
import sys, os, pathlib, tempfile, subprocess, json, hashlib

P = pathlib.Path
base = P(__file__).resolve().parent
arm, repo, dep = sys.argv[1:]
project, upstream = {"Q": ("Qatlib", "QuantumInfo"), "F": ("FQFP", "TauCeti")}[arm]
root = {project:P(repo).resolve(), upstream:P(dep).resolve()}
graph = json.loads((base/"modules.json").read_text())
stock = base.parent/"stock"
done = set()
hashes = {}
for line in (base/"sources.sha256").read_text().splitlines():
    digest, name = line.split("  ", 1)
    hashes[name] = digest
subprocess.run(["lean", "--version"], check=True)

with tempfile.TemporaryDirectory(prefix="layden-") as tmp:
    out = P(tmp)
    env = dict(os.environ)
    env["LEAN_PATH"] = tmp+os.pathsep+env.get("LEAN_PATH","")
    def build(source, module):
        name = module.replace(".", "/")
        target = out / (name+".olean")
        target.parent.mkdir(exist_ok=True, parents=True)
        if name+".lean" in hashes:
            data = (source / (name+".lean")).read_bytes()
            if hashlib.sha256(data).hexdigest() != hashes[name+".lean"]:
                print("Different source digest:", name, file=sys.stderr, flush=True)
        print(module, flush=True)
        subprocess.run(["lean", "-j2", "-R", str(source), "-o", str(target),
                        str(source / (name+".lean"))], env=env, check=True)
    def visit(module):
        if module in done or module not in graph:
            return
        for dep in graph[module]:
            visit(dep)
        build(root[module.split(".")[0]], module)
        done.add(module)
    for module in graph:
        if module.split(".")[0] in root:
            visit(module)
    for module in ["LaydenSpec", arm+"Proof", "Check"+arm]:
        build(stock, module)
