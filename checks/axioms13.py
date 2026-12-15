"""Exact finite checks for the one-pin construction. Python 3.10+, stdlib only.

The model counter below sees the actual clauses, including the clauses
auxiliary to the chain construction. It does not use the transfer identity.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product


class Horn:
    def __init__(self):
        self.n = 0
        self.clauses = []

    def fresh(self):
        self.n += 1
        return self.n

    def implies(self, x, literal):
        assert x > 0 and literal and x != abs(literal)
        self.clauses.append((-x, literal))

    def weight(self, pattern, k):
        assert k > 0
        prev = None
        exponent = 0
        for i in range((k - 1).bit_length()):
            if ((k - 1) >> i) & 1:
                b = self.fresh()
                if prev is None:
                    for lit in pattern:
                        self.implies(b, lit)
                else:
                    self.implies(b, prev)
                for _ in range(i - exponent):
                    self.implies(self.fresh(), b)
                prev, exponent = b, i

    def split(self, reserve):
        """Copies for the reserved pins are counted in the degree check."""
        new = Horn()
        occ = {i: [] for i in range(1, self.n + 1)}

        def copy(lit):
            fresh = new.fresh()
            occ[abs(lit)].append(fresh)
            return fresh if lit > 0 else -fresh

        for clause in self.clauses:
            new.clauses.append(tuple(map(copy, clause)))
        reserved = [copy(i) for i in reserve]
        for copies in occ.values():
            if not copies:
                new.fresh()
            if len(copies) >= 2:
                for i, b in enumerate(copies):
                    new.implies(b, copies[i - 1])
        degree = Counter(abs(x) for clause in new.clauses for x in clause)
        degree.update(reserved)
        assert all(d <= 3 for d in degree.values())
        return new, reserved

    def count(self, pins):
        clauses = tuple(self.clauses) + tuple((x,) for x in pins)
        assert all(len(c) <= 2 and sum(x > 0 for x in c) <= 1 for c in clauses)
        return dpll(clauses, self.n)


@lru_cache(maxsize=4096)
def dpll(clauses, free):
    while clauses:
        if () in clauses:
            return 0
        units = {c[0] for c in clauses if len(c) == 1}
        if not units:
            # Branch on the most frequent variable.
            x = Counter(abs(x) for c in clauses for x in c).most_common(1)[0][0]
            return sum(dpll(clauses + ((a,),), free) for a in (x, -x))
        if any(-x in units for x in units):
            return 0
        free -= len(units)
        clauses = tuple(
            tuple(x for x in c if -x not in units)
            for c in clauses if all(x not in units for x in c)
        )
    assert free >= 0
    return 1 << free


def pin(i, value):
    return i if value else -i


def test_weights():
    for k in range(1, 65):
        a = Horn()
        x, y = a.fresh(), a.fresh()
        a.weight((x, -y), k)
        for i, j in product(range(2), repeat=2):
            assert a.count([pin(x, i), pin(y, j)]) == (k if i and not j else 1)
    print("Guard chains of weights 1 to 64 agree on all four input patterns.")


def gate(table, x, y):
    return (table >> (2 * x + y)) & 1


def compile_channel(circuit, L):
    """A gate is (table, first predecessor, second predecessor)."""
    a = Horn()
    wires = [a.fresh(), a.fresh()]
    h = a.fresh()
    a.clauses.append((-h,))
    for i, (table, j, k) in enumerate(circuit):
        x, y = wires[j], wires[k]
        z, new_h = a.fresh(), a.fresh()
        local = sorted({x, y, h})
        for values in product(range(2), repeat=len(local)):
            v = dict(zip(local, values))
            v[z] = gate(table, v[x], v[y])
            v[new_h] = v[h] ^ (v[z] if i == len(circuit) - 1 else 0)
            a.weight(tuple(pin(bit, val) for bit, val in v.items()), 2**L - 3)
        h = new_h
        wires.append(z)
    return a, [wires[0], wires[1], h]


def test_circuits():
    cases = [([(table, 0, 1)], L) for table in range(16) for L in (3, 4)]
    # Repeated inputs, fan-out and reconvergence.
    cases.extend([
        ([(8, 0, 1), (1, 2, 2)], 4),
        ([(6, 0, 1), (14, 1, 2), (8, 2, 3)], 3),
        ([(8, 0, 1), (14, 0, 1), (4, 3, 2)], 3),
    ])
    checked = 0
    for circuit, L in cases:
        formula, reserve = compile_channel(circuit, L)
        for instance, (x, y, E) in [(formula, reserve), formula.split(reserve)]:
            for i, j in product(range(2), repeat=2):
                values = [i, j]
                for table, a, b in circuit:
                    values.append(gate(table, values[a], values[b]))
                counts = [
                    instance.count([pin(x, i), pin(y, j), pin(E, e)])
                    for e in (0, 1)
                ]
                assert sum(counts) == 2**(L * len(circuit))
                assert counts[0] - counts[1] == (-1)**values[-1] * (2**L - 4)**len(circuit)
                checked += 1
    print(f"{checked} circuit/input cases pass by direct Horn model counting, including degree three.")


def test_parity():
    checked = 0
    for t in range(1, 5):
        for w in range(4):
            for r in range(2**w + 1):
                for L, s in [(3, 1), (4, 3), (10, 8)]:
                    D = Fraction(2**L - 4, 2**L)**s
                    eta = (1 - D) / 2
                    p = Fraction(r, 2**w)
                    masses = {}
                    for word in product(range(2), repeat=t):
                        a = eta + D * (p if sum(word) % 2 else 1 - p)
                        masses[(1,) + word] = a / 2**t
                        masses[(0,) + word] = (1 - a) / 2**t
                    assert sum(masses.values()) == 1 and min(masses.values()) > 0
                    # Every proper marginal is a projection of one omitting one bit.
                    for omit in range(t + 1):
                        marginal = Counter()
                        for word, mass in masses.items():
                            marginal[word[:omit] + word[omit + 1:]] += mass
                        assert set(marginal.values()) == {Fraction(1, 2**t)}
                    prefix = (1,) + (0,) * (t - 1)
                    q = masses[prefix + (1,)] * 2**t
                    assert 2*q - 1 == D * (2*p - 1)
                    checked += 1
    print(f"{checked} parity laws pass strict-majority, tie and proper-marginal checks.")


def test_rare():
    checked = 0
    for w, m, s in product(range(7), range(2, 10), (1, 2, 3, 4, 5, 13)):
        L = w + 2*m + 5 + (s-1).bit_length()
        delta = Fraction(1, 2**(w + m + 2))
        D = Fraction(2**L - 4, 2**L)**s
        eta = (1 - D) / 2
        assert eta <= delta / 2**(m + 2) and D >= Fraction(1, 2)
        for r in range(2**w + 1):
            p = Fraction(r, 2**w)
            pin_prob = eta + D * (delta + p) / 2
            q = (eta + D * p) / (2*pin_prob)
            if r == 0:
                assert pin_prob <= delta and q <= Fraction(1, 2**m)
            else:
                assert pin_prob >= Fraction(1, 2**(w + 2)) and 1-q <= Fraction(1, 2**m)
            checked += 1
    print(f"{checked} rare-event cases pass posterior and information bounds.")


if __name__ == "__main__":
    test_weights()
    test_circuits()
    test_parity()
    test_rare()
