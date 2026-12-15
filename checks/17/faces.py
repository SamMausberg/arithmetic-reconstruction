"""Finite test of the smallest-face lemma for the order of any 2-Lipschitz price.
Normalize the empty word's price to 0. Negative prices are allowed.
Run with Python 3.10+ and assertions enabled.
"""

def prices(m):
    size = 1 << m
    table = [0] * size

    def complete(k):
        if k == size:
            yield table.copy()
            return
        neighbour = [table[k ^ (1 << i)] for i in range(m) if k >> i & 1]
        for a in range(max(neighbour)-2, min(neighbour)+3):
            table[k] = a
            yield from complete(k+1)
    yield from complete(1)


def test(m):
    size = 1 << m
    words = range(size)
    faces = []
    for mask in range(1, 1 << size):
        lower, upper = size-1, 0
        for b in words:
            if mask >> b & 1:
                lower &= b
                upper |= b
        f = mask & (mask-1)
        vertex = (mask ^ f).bit_length()-1
        vertices = sum(1 << b for b in words if b & lower == lower and b & upper == b)
        faces.append((mask,f,vertex,vertices))
    tested = 0
    for p in prices(m):
        tested += 1
        lows = [sum(1 << x for x in words if p[b]-p[x] == 2*(x^b).bit_count())
                for b in words]
        common = [(1 << size)-1]
        for mask,f,vertex,vertices in faces:
            c = common[f] & lows[vertex]
            assert not c or c & vertices
            common.append(c)
        for b in words:
            for i in range(m):
                a = b ^ (1 << i)
                assert bool(lows[a] & lows[b]) == (abs(p[a]-p[b]) == 2)
    print(f"{m} bits, {tested} normalized price tables, {tested*len(faces)} nonempty question families")


if __name__ == "__main__":
    for m in (1,2,3):
        test(m)
