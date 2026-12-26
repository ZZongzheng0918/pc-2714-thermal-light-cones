"""Exhaust the local Pauli selectors of the short-interval appendix.

Sites are numbered 0 through y. In each two-bit site the low bit marks
an X factor and the high bit a Z factor. Products use XOR modulo phase.
First-order checks track letters. Cubic checks retain the full phase.
"""

I, X, Z, Y = range(4)


def letters(entries):
    return sum(p << (2 * j) for j, p in entries)


def anticommute(p, q, low_bits):
    crossings = ((p & (q >> 1)) ^ ((p >> 1) & q)) & low_bits
    return bin(crossings).count("1") % 2 == 1


def selectors(x, y):
    for j in range(x, y - 1):
        yield (j, Y), (j, j + 2), ((j, X), (j + 1, I), (j + 2, Z))
    yield (y - 1, Y), (y - 2, y), ((y - 2, Y), (y - 1, Y), (y, Z))
    for j in range(x + 1, y):
        yield (j, Z), (j - 1, j + 1), ((j - 1, Y), (j, Z), (j + 1, Z))
    yield (y, Z), (y - 2, y), ((y - 2, Y), (y - 1, X), (y, I))
    if x > 0:
        yield (y, Y), (x - 1, x), ((x - 1, Z), (x, Y), (y, Y))


def check_chain(n, x):
    y = n - 1
    low_bits = letters((j, X) for j in range(n))
    terms = {(j,): letters([(j, X)]) for j in range(n)}
    for j in range(n):
        for k in range(j + 1, n):
            terms[j, k] = letters([(j, Z), (k, Z)])
    strings = {}
    for j in range(x, n):
        for p in (Z, Y):
            strings[j, p] = letters([(i, X) for i in range(x, j)] + [(j, p)])

    words = [(src, None, g) for src, g in strings.items()]
    for src, g in strings.items():
        for term, op in terms.items():
            if anticommute(op, g, low_bits):
                words.append((src, term, g ^ op))

    seen = set()
    for src, bond, local in selectors(x, y):
        mask = letters((j, 3) for j, _ in local)
        target = letters(local)
        hits = [(s, t) for s, t, w in words if w & mask == target]
        assert hits == [(src, bond)], (n, x, src, bond, hits)
        assert src not in seen
        seen.add(src)

    exceptional = {(x, Z)}
    if x == 0:
        exceptional.add((y, Y))
    assert seen == set(strings) - exceptional
    for src in exceptional:
        j, p = src
        partner = (j, Y if p == Z else Z)
        hits = [(t, w) for s, t, w in words if s == src and t is not None]
        assert hits == [((j,), strings[partner])], (n, x, src, hits)
    # The two cubic selectors, including their phases. A path records
    # its ordered Hamiltonian factors and its exact coefficient for i[H,.]
    # after removing the couplings.
    def phase(op, word, sites):
        z = 2j
        for a in sites:
            l, r = (op >> (2*a)) & 3, (word >> (2*a)) & 3
            if l and r and l!=r:
                z *= 1j if (l,r) in ((X,Y),(Y,Z),(Z,X)) else -1j
        assert z.imag==0
        return int(z.real)
    candidates=[((x,Z),[(x,Y),(x+1,I),(x+2,Z),(x+3,Z)])]
    if x==0:
        candidates.append(((y,Y),[(y-3,Y),(y-2,Y),(y-1,X),(y,Z)]))
    paths=[]
    for source in exceptional:
        layer=[(strings[source],1,())]
        for _ in range(3):
            layer=[(w ^ op, coeff*phase(op,w,term), path+(term,))
                   for w,coeff,path in layer for term,op in terms.items()
                   if anticommute(op,w,low_bits)]
        paths.extend((source,*v) for v in layer)
    for src,local in candidates:
        mask=letters((j,3) for j,_ in local)
        target=letters(local)
        assert all(w & mask != target for _,_,w in words)
        out=[(q,c,path) for q,w,c,path in paths if w & mask==target]
        assert len(out)==2 and sum(t[1] for t in out)==-16,(n,x,out)
        for q,c,path in out:
            assert q==src and path[0]==(src[0],) and c==-8
            assert sorted(j-i for i,j in path[1:])==[2,3]
    return len(seen), len(strings), len(words) - len(strings), len(seen) * len(words)


def main():
    rows = [check_chain(n, x) for n in range(4, 26) for x in range(n - 3)]
    totals = (len(rows), *(sum(col) for col in zip(*rows)))
    assert totals == (253, 5291, 5566, 377223, 11232507), totals
    print("Cubic selectors with signed coefficients:", sum(1+int(x==0) for n in range(4,26) for x in range(n-3)))
    names = ("configurations", "selectors", "strings", "nonzero_commutators", "comparisons")
    print(" ".join(f"{name}={value}" for name, value in zip(names, totals)))


if __name__ == "__main__":
    main()
