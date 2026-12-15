"""The sparse diagonal construction, Section 3 of the interleavings paper.
Holes start out independently. Assignments are used only to produce
a witness or near-witness. All indices in the code start at zero.
"""
from collections import defaultdict, Counter
from itertools import product


class Rectangle:
    """Entries are (is_hole, value). Only ones and holes are stored."""
    def __init__(self):
        self.d = 0
        self.H, self.L = [], []
        self.nodes = defaultdict(list)
        self.wires = {}

    def row(self):
        self.H.append({})
        return self.H[-1]

    def slot(self, row, value=1, hole=False):
        i = self.d
        self.d += 1
        row[i] = (hole, value)
        return i

    def test(self, *indices):
        col = {i: (False, 1) for i in indices}
        assert len(col) == len(indices)
        self.L.append(col)
        return col

    def link(self, i, row, j, other):
        assert row is not other and row[i][1] == other[j][1]
        u = self.slot(row)
        other[u] = (False, 1)
        test = self.test(i, j)
        test[u] = (True, -row[i][1])
        return test

    def node(self, name, sign=1):
        row = self.row()
        x = self.wires[name]
        pos = self.slot(row, x, True)
        neg = self.slot(row, -x, True)
        self.test(pos, neg)
        self.nodes[name].append((pos, row))
        return (pos if sign == 1 else neg, row)

    def tie(self, name, row, sign=1):
        i = self.slot(row, sign*self.wires[name], True)
        node, other = self.node(name, sign)
        test = self.link(i, row, node, other)
        return i, test

    def circuit(self, wires, equations):
        self.wires = wires
        for op, *names in equations:
            if op in ('0', '1'):
                i, row = self.node(names[0], 1 if op == '0' else -1)
                self.test(i) if op == '0' else self.test(i, self.slot(row))
                continue
            x, y, z = names
            a = self.row()
            p, test = self.tie(x, a)
            r, _ = self.tie(z, a, -1)
            if op == '+':
                q, _ = self.tie(y, a)
                self.test(p, q, r)
            else:
                assert op == '*'
                b = self.row()
                b[p] = (False, 1)
                q, _ = self.tie(y, b, -1)
                s = self.slot(b)
                test[s] = (True, -1)
                self.test(q, r)[p] = (True, self.wires[y])
        for name in wires:
            while len(self.nodes[name]) < 2:
                self.node(name)
            for (i, row), (j, other) in zip(self.nodes[name], self.nodes[name][1:]):
                self.link(i, row, j, other)
        return self

    def entries(self):
        result = {(i, i): (False, 1) for i in range(self.d)}
        for i, row in enumerate(self.H):
            for j, entry in row.items():
                result[self.d+i, j] = entry
        for j, col in enumerate(self.L):
            for i, entry in col.items():
                result[i, self.d+j] = entry
        for axis in range(2):
            assert max(Counter(key[axis] for key in result).values()) <= 6
        return result

    def residual(self, mod):
        return {(i, j): x for i, row in enumerate(self.H) for j, col in enumerate(self.L)
                if (x := sum(row[k][1]*col[k][1] for k in row.keys() & col.keys()) % mod)}

    def graph(self):
        """Two triplications, with the inverse Schur block in between."""
        m, n = self.d+len(self.H), self.d+len(self.L)
        k = 3*(m+n)
        fixed, holes = [], []
        for (i, j), (hole, v) in self.entries().items():
            for a, b in product(range(3), repeat=2):
                pair = (3*i+a, 3*(m+j)+b)
                if hole:
                    holes.append((pair, v))
                else:
                    fixed.append(pair)
        singles = [0]*k
        for pair, v in holes:
            for i in pair:
                singles[i] -= v
        h = len(holes)
        def second(i, a):
            return h+3*i+a
        def last(i):
            return 4*h+i
        e = {(last(i), last(j)) for i, j in fixed}
        for i, (pair, _) in enumerate(holes):
            for a in range(3):
                e.add((i, second(i, a)))
                for j in pair:
                    e.add((second(i, a), last(j)))
        diag = [v for _, v in holes]+[0]*(3*h)+singles
        assert all(0 <= i < j < len(diag) for i, j in e)
        return e, diag, 2*h+2*self.d


def split_graph(edges, diag, budget):
    """Subdivide the doubled cycles before duplicating the nonroot positions."""
    degrees = Counter(i for e in edges for i in e)
    order = len(diag)
    pairs = []
    terminals = defaultdict(list)
    expanded = set()
    def position():
        nonlocal order
        p = (order, order+1)
        order += 2
        return p
    for i in range(len(diag)):
        d = degrees[i]
        if not d:
            continue
        cycle = [(i,)]+[position() for _ in range(6*d-1)]
        for x, y in zip(cycle, cycle[1:]+cycle[:1]):
            pairs.extend([(x, y), (x, y)])
        for j in range(d):
            t = position()
            terminals[i].append(t)
            pairs.extend((t, cycle[6*j+a]) for a in (1, 3, 5))
    for i, j in sorted(edges):
        expanded.update(product(terminals[i].pop(), terminals[j].pop()))
    # Each instance of a parallel edge gets its own connector.
    budget += order-len(diag)
    for x, y in pairs:
        expanded.update((i, order) for i in x+y)
        order += 1
    assert max(Counter(i for e in expanded for i in e).values()) <= 5
    assert all(0 <= i < j < order for i, j in expanded)
    return expanded, diag+[0]*(order-len(diag)), budget


def binary_rank(edges, diag, check_kernel=False):
    """Sparse elimination on the actual matrix. No Schur reductions.
    Optionally check each coordinate occurs in some right kernel vector.
    """
    rows = [{i} if x % 2 else set() for i, x in enumerate(diag)]
    for i, j in edges:
        rows[i].add(j)
        rows[j].add(i)
    basis = {}
    for row in rows:
        while row:
            i = max(row)
            if i not in basis:
                basis[i] = row
                break
            row ^= basis[i]
    if check_kernel:
        # Back substitution. The value at each coordinate is a linear
        # form over the independent free coordinates, encoded by bits.
        forms = []
        free = 0
        for i in range(len(rows)):
            if i not in basis:
                value = 1 << free
                free += 1
            else:
                value = 0
                for j in basis[i]:
                    if j != i:
                        value ^= forms[j]
            assert value, ("forced zero coordinate", i)
            forms.append(value)
    return len(basis)


def main():
    gates = [("1", "u"), ("0", "o"), ("*", "x", "y", "z"),
             ("+", "z", "x", "v"), ("+", "x", "x", "w")]
    total, changed = 0, 0
    answers = []
    for mod in (2, 3, 4, 5, 6, 8, 9):
        for x, y in product(range(mod), repeat=2):
            wires = dict(x=x, y=y, u=1, o=0, z=x*y % mod,
                         v=(x*y+x) % mod, w=2*x % mod)
            a = Rectangle().circuit(wires, gates)
            assert not a.residual(mod)
            for gate in ("z", "v", "w", "o", "u"):
                bad = Rectangle().circuit({**wires, gate: wires[gate]+1}, gates)
                assert bad.residual(mod)
                changed += 1
            total += 1
            if mod == 2:
                small = a.graph()
                assert binary_rank(*small[:2], check_kernel=True) == small[-1]
                if not answers:
                    topology = (small[0], len(small[1]), small[2])
                    g, diag, budget = split_graph(*small)
                    padding = [0]*(len(diag)-len(small[1]))
                assert (small[0], len(small[1]), small[2]) == topology
                assert binary_rank(g, small[1]+padding) == budget
                ans = tuple(v % 2 for v in small[1])
                for other in answers:
                    assert sum(i != j for i, j in zip(ans, other)) >= 9
                answers.append(ans)
                b = Rectangle().circuit({**wires, "u": 0}, gates)
                e, wrong, cutoff = b.graph()
                assert (e, len(wrong), cutoff) == topology
                assert binary_rank(g, wrong+padding) == budget+2
    print("HL vanishes on", total, "valid assignments over seven residue rings.")
    print("Detected all", changed, "individual changes.")
    print("Before splitting, kernel checked at all", len(small[1]), "coordinates for each binary witness.")
    print("Maximum degree:", max(Counter(i for edge in g for i in edge).values()))
    print("Binary graph order, edges, budget:", len(diag), len(g), budget)
    print("Direct binary ranks on four witnesses and four one-error lifts:", budget, budget+2)
    print("All witness diagonals distinguished.")


if __name__ == "__main__":
    main()
