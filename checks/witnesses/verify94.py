#!/usr/bin/env python3
"""Reconstruct G94 independently and check its fitting over the integers.

Uses only the Python standard library. The rank lower bound and the
all-size statement are proved in Tri94.lean. This separate test evaluates
every specified fitting block on every standard basis vector and finds
a minor of determinant -1 in each displayed fit.
"""
import argparse
from itertools import combinations, permutations
import json
from pathlib import Path

GATES = ("AA=D", "TA=U", "DT=U", "ST=1", "CD=J", "DC=J",
         "CA=W", "AC=X", "H+X=W", "HB=1")
SYMBOLS = "01ACTSBDUJWXH"


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def neg(x):
    return tuple(-a for a in x)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def axes():
    e = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    one = (1, 1, 1)
    f = {"U": ((1, 1, -1), one)}
    for i in range(3):
        f[f"P{i}"] = (e[i], e[i])
        f[f"B{i}"] = (e[i], one)
    for i, j, k in permutations(range(3)):
        f[f"R{i}{j}"] = (e[i], add(e[i], e[j]))
        f[f"C{i}{j}"] = (sub(e[i], e[j]), e[i])
        f[f"T{i}{j}"] = (sub(e[i], e[j]), add(e[i], e[k]))
    return f


def gate_parts(g):
    if "+" in g:
        x, _, y, _, z = g
        return (x, z), ("0", y), y, "1"
    x, y, _, z = g
    return (z, x), (y, "1"), "0", y


def graph():
    f = axes()
    vertices = set(f)
    banned = []

    def ban(x, *ys):
        for y in ys:
            if x == y:
                raise ValueError("Repeated endpoint")
            banned.append((x, y))

    for x, y in combinations(f, 2):
        if not dot(f[x][1], f[y][0]) and not dot(f[y][1], f[x][0]):
            ban(x, y)
    for s in SYMBOLS:
        m, a, b = "master." + s, "reader1." + s, "reader2." + s
        vertices.update((m, a, b))
        ban(m, "C12", "C21", a, b)
        ban(a, "P2", "C20")
        ban(b, "P1", "C10")
    ban("master.0", "P1")
    ban("master.1", "C10")
    for g in GATES:
        p, c, k = "primary." + g, "calibrate." + g, "column." + g
        vertices.update((p, c, k))
        row, ctrl, _, _ = gate_parts(g)
        for i, x in ((p, row), (c, ctrl)):
            ban(i, "reader1." + x[0], "reader2." + x[1], k)
        if "+" in g:
            ban(k, "R21")
        else:
            ban(k, "P0", "C02")
    names = sorted(vertices)
    index = {s: i for i, s in enumerate(names)}
    pairs = sorted({tuple(sorted((index[x], index[y]))) for x, y in banned})
    assert len(names) == 94 and len(pairs) == 249
    return {"vertices": names, "nonedges": [list(p) for p in pairs]}


def operators(n):
    zero = (0,) * n
    p = list(range(0, n, 2)) + list(range(1, n, 2))
    inv = [0] * n
    for i, j in enumerate(p):
        inv[j] = i

    def a(x):
        return x[1:] + (0,)

    def t(x):
        return tuple(x[j] for j in inv)

    def c(x):
        return tuple(y if not i % 2 else 0 for i, y in enumerate(x))

    def b(x):
        # As in TriShift.lean, the first coordinate is -x[0]. The book
        # uses zero there. H kills that coordinate, so HB is unchanged.
        return (-x[0],) + tuple(y if not i % 2 else -y for i, y in enumerate(x[:-1]))

    return {"0": lambda x: zero, "1": lambda x: x, "A": a, "C": c,
            "T": t, "S": lambda x: tuple(x[j] for j in p), "B": b,
            "D": lambda x: a(a(x)), "U": lambda x: t(a(x)),
            "J": lambda x: c(a(a(x))), "W": lambda x: c(a(x)),
            "X": lambda x: a(c(x)), "H": lambda x: sub(c(a(x)), a(c(x)))}


def fitting(n):
    f = axes()
    op = operators(n)
    zero = (0,) * n
    err = {"DT=U": 2 * ((n - 1) // 2), "HB=1": n - 1}

    def column(s, x):
        if s in f:
            return tuple(tuple(k * y for y in x) for k in f[s][0]) + (0,)
        kind, z = s.split(".")
        if kind == "reader1":
            return neg(op[z](x)), x, zero, 0
        if kind == "reader2":
            return neg(op[z](x)), zero, x, 0
        if kind == "column":
            row, _, y, w = gate_parts(z)
            t, u = op[y](x), neg(op[w](x))
            extra = 0
            if z in err:
                extra = add(add(t, op[row[0]](x)), op[row[1]](u))[err[z]]
            return t, x, u, extra
        return x, zero, zero, 0

    def row(s, w):
        x, y, z, t = w
        if s in f:
            a, b, c = f[s][1]
            return tuple(a*i + b*j + c*k for i, j, k in zip(x, y, z))
        kind, g = s.split(".")
        if kind in ("reader1", "column"):
            return y
        if kind == "reader2":
            return z
        if kind == "master":
            u, v = g, g
        else:
            u, v = gate_parts(g)[int(kind == "calibrate")]
        val = add(add(x, op[u](y)), op[v](z))
        if kind == "primary" and g in err and t:
            return tuple(a - t if i == err[g] else a for i, a in enumerate(val))
        return val

    return row, column


def unit_minor(row, column, n):
    """Take the three anchor blocks and one row and column of the HB test.

    The anchor submatrix is the identity. Eliminate the three components
    of the last column against it and read the remaining scalar.
    """
    anchors = ("P0", "P1", "P2")
    zero = (0,) * n
    for j in range(n):
        basis = tuple(int(i == j) for i in range(n))
        for a in anchors:
            vector = column(a, basis)
            for b in anchors:
                if row(b, vector) != (basis if a == b else zero):
                    raise ValueError(f"Bad anchor submatrix at N={n}")
    last = column("column.HB=1", (0,) * (n-1) + (1,))
    reduced = last
    for a in anchors:
        term = column(a, row(a, last))
        reduced = tuple(sub(x, y) for x, y in zip(reduced[:3], term[:3])) + (
            reduced[3] - term[3],)
    if any(row(a, reduced) != zero for a in anchors):
        raise ValueError(f"Elimination failed at N={n}")
    return row("primary.HB=1", reduced)[-1]


def verify(data, n):
    names = data["vertices"]
    forbidden = {s: [] for s in names}
    for i, j in data["nonedges"]:
        forbidden[names[i]].append(names[j])
        forbidden[names[j]].append(names[i])
    row, column = fitting(n)
    if unit_minor(row, column, n) != -1:
        raise ValueError(f"No unit minor at N={n}")
    op = operators(n)
    for j in range(n):
        e = tuple(int(i == j) for i in range(n))
        ref = (0,) + tuple(y if i % 2 == 0 else -y for i, y in enumerate(e[:-1]))
        if op["H"](op["B"](e)) != op["H"](ref):
            raise ValueError(f"Different HB maps at N={n}, index {j}")
        for s in names:
            v = column(s, e)
            if row(s, v) != e:
                raise ValueError(f"Bad diagonal at N={n}, column {s}, index {j}")
            for r in forbidden[s]:
                if any(row(r, v)):
                    raise ValueError(f"Bad zero at N={n}, row {r}, column {s}, index {j}")


def main():
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("graph", type=Path, nargs="?", default=Path(__file__).with_name("G94.json"))
    a.add_argument("--sizes", nargs="+", type=int, default=[*range(1, 9), 17, 32])
    args = a.parse_args()
    data = graph()
    canonical = (json.dumps(data, separators=(",", ":")) + "\n").encode("ascii")
    if canonical != args.graph.read_bytes():
        raise ValueError("The reconstructed graph and supplied JSON differ")
    print("Exact match with 94 vertices, 249 nonedges, 4122 edges.")
    for n in args.sizes:
        if n < 1:
            raise ValueError("Block sizes must be positive")
        verify(data, n)
        print(f"N={n} verified 94 diagonal blocks and 498 zero blocks over Z, rank {3*n+1} with minor -1")


if __name__ == "__main__":
    main()
