#!/usr/bin/env python3
"""Rebuild the local library in an empty path, then audit its joint import.

Run from the Lean directory with 'lake env python3 verify.py'.
The optional --output changes only the report directory.
"""

import argparse
import csv
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
PIN = 'f897ebcf72cd16f89ab4577d0c826cd14afaafc7'
EXPECTED = {'propext', 'Classical.choice', 'Quot.sound'}


def require(condition, message):
    if not condition:
        raise SystemExit(str(message))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def table(file, columns, rows):
    with file.open('w', encoding='utf-8', newline='') as out:
        writer = csv.writer(out, lineterminator='\n')
        writer.writerow(columns)
        writer.writerows(rows)


def inventory():
    local = [Path('Arithmetic.lean'), *sorted(Path('Arithmetic').rglob('*.lean'))]
    found = {p.relative_to(ROOT) for p in ROOT.rglob('*.lean')
             if not {'.lake', '.git', 'build', '.venv'} & set(p.relative_to(ROOT).parts)}
    require(found == set(local), 'Unexpected or missing Lean files: ' + str(found ^ set(local)))
    sources = {'.'.join(p.with_suffix('').parts): p for p in local}
    require(len(sources) == len(local), 'Duplicate local module name')
    graph = {}
    forbidden = re.compile(
        r'\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by|extern)\b'
        r'|\bdecide\s*\+native\b|\bset_option\s+(?:debug\.skipKernelTC|warningAsError)\b')
    for mod, file in sources.items():
        text = file.read_text(encoding='utf-8')
        # In this tree each import is one line and refers to a single module.
        imports = re.findall(r'^import ([a-zA-Z0-9_.]+)$', text, re.M)
        require(len(imports) == len(re.findall(r'^\s*import\b', text, re.M)),
                f'Use a single, unindented import per line in {file}')
        for dep in imports:
            require(dep in sources or dep.split('.')[0] in {'Mathlib', 'Lean', 'Init', 'Std'},
                    f'Unresolved dependency of {file}: {dep}')
        hit = forbidden.search(text)
        require(not hit, f'Check proof marker or unsafe directive in {file}: {hit}')
        graph[mod] = {i for i in imports if i in sources}
    seen = set()
    pending = ['Arithmetic']
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(graph[name] - seen)
    require(seen == set(sources), 'Not imported by Arithmetic.lean: ' + str(set(sources) - seen))
    traces = sorted(Path('Traces').glob('*.res'))
    require(len(traces) == 7, 'Expected seven resolution certificates')
    inputs = [*local, *traces, Path('lean-toolchain'), Path('lake-manifest.json'),
              Path('lakefile.toml'), Path('tools/Collect.lean.in')]
    return sources, graph, {p: sha(p) for p in inputs}


def environment(build):
    version = subprocess.check_output(['lean', '--version'], text=True).strip()
    require('version 4.24.0,' in version, 'Use the pinned Lean toolchain.')
    packages = json.loads(Path('lake-manifest.json').read_text())['packages']
    packages = {record['name']: record['rev'] for record in packages}
    require(packages.get('mathlib') == PIN, 'Unexpected Mathlib revision')
    # Exclude both existing local build products and arbitrary search paths.
    env = os.environ.copy()
    lib = [str(build)]
    for name, rev in packages.items():
        pkg = Path('.lake/packages') / name
        require(pkg.exists(), f'Install dependencies with lake exe cache get. Missing {name}')
        actual = subprocess.check_output(['git', '-C', pkg, 'rev-parse', 'HEAD'], text=True).strip()
        require(actual == rev, f'Unexpected revision for {name}: {actual}')
        base = (pkg / '.lake/build/lib/lean').resolve()
        require(not (base / 'Arithmetic').exists() and not (base / 'Arithmetic.olean').exists(),
                f'Local module shadowed by package {name}')
        lib.append(str(base))
    env['LEAN_PATH'] = os.pathsep.join(lib)
    env['LEAN_NUM_THREADS'] = '1'
    return env, version


def run(env, *args):
    cmd = ['lean', '-j1', '-DwarningAsError=true', *args]
    out = subprocess.run(cmd, env=env, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT)
    if out.returncode or re.search(r'warning:|error:|sorryAx', out.stdout):
        raise RuntimeError(' '.join(map(str, cmd)) + '\n' + out.stdout[-5000:])
    return out.stdout


def rebuild(sources, graph, build, env, jobs):
    def compile_one(mod):
        source = sources[mod]
        olean = build / source.with_suffix('.olean')
        olean.parent.mkdir(exist_ok=True, parents=True)
        run(env, '-o', olean, source)
        require(olean.is_file(), f'Lean did not produce {olean}')

    # Start long dependency chains early.
    parents = {m: set() for m in graph}
    for m, deps in graph.items():
        for d in deps:
            parents[d].add(m)
    priority = {'Arithmetic': 0}
    while len(priority) < len(graph):
        left = set(graph) - priority.keys()
        ready = [m for m in left if parents[m] <= priority.keys()]
        require(ready, 'Import cycle: ' + ', '.join(sorted(left)[:5]))
        for m in ready:
            priority[m] = 1 + max(priority[p] for p in parents[m])
    pending = set(sources)
    active, done = {}, set()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or active:
            ready = sorted((m for m in pending if graph[m] <= done), key=lambda m: (-priority[m], m))
            for m in ready[:jobs-len(active)]:
                pending.remove(m)
                active[pool.submit(compile_one, m)] = m
            require(active, 'No module ready for compilation')
            for fut in wait(active, return_when=FIRST_COMPLETED).done:
                fut.result()
                done.add(active.pop(fut))
                if not len(done) % 50 or len(done) == len(sources):
                    print(f'Checked {len(done)} of {len(sources)}', flush=True)


def exports(build, env):
    messages = []
    for mod, entry, graph in [
        ('Arithmetic.Rank.Fittings.GraphDump', 'GraphDump.compare', 'G922.json'),
        ('Arithmetic.Rank.Ternary.TriDump', 'TriDump.compare', 'G94.json')
    ]:
        main = build / 'Compare.lean'
        main.write_text(f'import {mod}\n\ndef main := {entry}\n')
        witness = ROOT.parent / 'checks' / 'witnesses' / graph
        response = run(env, '--run', main, witness).strip()
        require('Exact match' in response, f'No graph comparison for {graph}')
        messages.append(response)
        print(response, flush=True)
    return messages


def collect(sources, build, env, output):
    names = build / 'imports.txt'
    names.write_text('\n'.join(sorted(sources)), encoding='utf-8')
    records = build / 'theorems.jsonl'
    cmd = build / 'Collect.lean'
    collector = Path('tools/Collect.lean.in').read_text(encoding='utf-8')
    collector = collector.replace('"@NAMES@"', json.dumps(str(names), ensure_ascii=False))
    collector = collector.replace('"@OUTPUT@"', json.dumps(str(records), ensure_ascii=False))
    cmd.write_text(collector, encoding='utf-8')
    print('Traversing the transitive dependencies of all local declarations.', flush=True)
    audit = run(env, cmd)
    counts, allowed = {}, set()
    total = None
    for line in audit.splitlines():
        fields = line.split('\t')
        if fields[0] == 'CHECKED':
            counts[fields[1]] = [int(s) for s in fields[2:]]
        elif fields[0] == 'ALLOWED':
            allowed.add(fields[1])
        elif fields[0] == 'TOTAL':
            total = tuple(map(int, fields[1:]))
    require(counts.keys() == sources.keys(), 'Incomplete declaration audit')
    require(allowed <= EXPECTED, f'Unexpected axioms: {allowed - EXPECTED}')
    with records.open(encoding='utf-8') as inp:
        proofs = sorted(json.loads(line) for line in inp)
    require(total == (len(sources), len(proofs)) and len(proofs) == sum(t for _, t in counts.values()),
            'The theorem inventory is incomplete')
    require(len(proofs) == len({(m, t) for m, t, _ in proofs}), 'Duplicate theorem rows')
    output.mkdir(parents=True, exist_ok=True)
    table(output / 'Statements.csv', ('Module', 'Declaration', 'Type'),
          ((m, t, ty) for m, t, ty in proofs))
    table(output / 'Modules.csv', ('Module', 'Source', 'Declarations', 'Theorem constants', 'SHA256'),
          ((m, str(sources[m]), *counts[m], sha(sources[m])) for m in sorted(counts)))
    return dict(local_modules=len(sources), local_declarations=sum(d for d, _ in counts.values()),
                theorem_constants=len(proofs), transitive_axioms=sorted(allowed))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output', type=Path, default=ROOT / 'build/audit')
    p.add_argument('-j', '--jobs', type=int, default=int(os.getenv('AUDIT_JOBS', '3')))
    p.add_argument('--inventory', action='store_true', help='only inspect the sources and imports')
    args = p.parse_args()
    require(args.jobs > 0, 'Use at least one worker')
    sources, graph, inputs = inventory()
    print(f'{len(sources)} modules including the joint import. No forbidden markers.', flush=True)
    if args.inventory:
        return
    with tempfile.TemporaryDirectory(prefix='reconstruction-') as tmp:
        out = Path(tmp).resolve()
        env, version = environment(out)
        print(version, flush=True)
        rebuild(sources, graph, out, env, args.jobs)
        graphs = exports(out, env)
        results = collect(sources, out, env, args.output)
        require(all(sha(p) == h for p, h in inputs.items()), 'Source changed during the audit')
        results.update(lean=version, mathlib=PIN, graph_exports=graphs, warnings_as_errors=True,
                       local_build='fresh', resolution_traces=7)
        table(args.output / 'Inputs.csv', ('Source', 'SHA256'),
              ((str(p), h) for p, h in sorted(inputs.items())))
        report = json.dumps(results, indent=2) + '\n'
        (args.output / 'Verification.json').write_text(report)
        print(report, end='')


if __name__ == '__main__':
    try:
        main()
    except (RuntimeError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
