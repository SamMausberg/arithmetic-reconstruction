"""Independent checks of simultaneous residue compression by disjoint greedy independent lists."""
from itertools import product
from random import Random


def spaces(k):
    seen = {frozenset([0])}
    layer = list(seen)
    for flat in layer:
        for v in range(1, 1 << k):
            if v not in flat:
                L = flat | {x ^ v for x in flat}
                if L not in seen:
                    seen.add(L)
                    layer.append(L)
    return sorted(seen, key=lambda flat: (len(flat), sorted(flat)))


def abbreviate(word, k):
    output = [word[0]]
    capacity = [k, k] + [i for i in range(k-1, 0, -1) for _ in range(4)]
    spans = [{0} for _ in capacity]
    for u, v in zip(word, word[1:]):
        diff = u ^ v
        for span, rank in zip(spans, capacity):
            if len(span) < 1 << rank and diff not in span:
                span.update({w ^ diff for w in span})
                output.append(v)
                break
    assert len(output) <= 2*k*k + 1
    return output


def generate(k, rng):
    if k == 1:
        yield from product(range(2), repeat=10)
    elif k == 2:
        yield from product(range(4), repeat=7)
    for _ in range(100):
        yield [rng.randrange(1 << k) for _ in range(4*k*k)]
    for flat in spaces(k):
        if len(flat) == 1 << k:
            continue
        a = len(flat).bit_length()-1
        runs = 4*(k-a)-2
        for length in [runs-1, runs, runs+1, runs+2]:
            q = []
            for _ in range(length):
                base = rng.randrange(1 << k)
                q.extend(base ^ rng.choice(sorted(flat)) for _ in range(2*k+3))
            yield q


def check(k):
    rng = Random(562503+k)
    subspaces = spaces(k)[:-1]
    checks = 0
    for word in generate(k, rng):
        kept = abbreviate(word, k)
        all_d = [x ^ y for x, y in zip(word, word[1:])]
        kept_d = [x ^ y for x, y in zip(kept, kept[1:])]
        for flat in subspaces:
            a = len(flat).bit_length()-1
            limit = 4*(k-a)-2
            transitions = [d for d in kept_d if d not in flat]
            if len(transitions) < limit:
                original = [d for d in all_d if d not in flat]
                assert len(transitions) == len(original)
                assert all(x ^ y in flat for x, y in zip(original, transitions))
            checks += 1
    print(k, checks, 'residue comparisons passed')


if __name__ == "__main__":
    for k in range(1,6):
        check(k)
