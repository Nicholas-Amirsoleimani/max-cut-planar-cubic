"""The examples of the paper, in whole numbers.  python3 programs/check_examples.py   (a few seconds)
Figure 1: the numbers in the caption.  Section 4: the graphs whose largest bipartite subgraph has 47n/38 edges."""
from itertools import combinations, product
from triangulations import cap, check_sphere, components, edges, fill, neighbors, two_classes


def least_join(faces, T):
    """least number of edges of a T-join, by going through all even vertex sets"""
    num = {v: i for i, v in enumerate(sorted(neighbors(faces)))}
    E = [sum(1 << num[v] for v in e) for e in edges(faces)]
    goal, level, seen, t = sum(1 << num[v] for v in T), {0}, {0}, 0
    while goal not in seen:
        level = {s ^ e for s in level for e in E}-seen
        seen |= level
        t += 1
    return t


def sides(nb):
    return {K for S in combinations(sorted(nb), 3) if all(b in nb[a] for a, b in combinations(S, 2))
            for part in [components(nb, S)] if len(part) > 1 for K in part}


# ---- Figure 1
faces, X, Y, T = two_classes()
check_sphere(faces)
nb = neighbors(faces)
odd = {v: [K for K in components(nb, Z) if len(K & T) % 2] for v, Z in (('X', X), ('Y', Y))}
near = lambda K: {w for v in K for w in nb[v]}-K
assert all(len(odd[v]) == 4 and all(len(near(K)) == 3 for K in odd[v]) for v in 'XY')
ends = [K for K in odd['X'] if not Y <= K]+[K for K in odd['Y'] if not X <= K]
leaves = [A for A in sides(nb) if not any(B < A for B in sides(nb))]
lam = sum(A <= T for A in leaves)
print('Figure 1: N = %d, ends %d, occupied directions %d, lambda = %d, t = %d' % (len(nb), len(ends), 8-len(ends), lam, least_join(faces, T)))
assert (len(nb), len(ends), lam, least_join(faces, T)) == (14, 6, 6, 7)


# ---- Section 4
def dual(faces):
    at = {}
    for i, f in enumerate(faces):
        for e in combinations(f, 2):
            at.setdefault(frozenset(e), []).append(i)
    return at


def best_in_piece():
    """best[s]: most edges between the two sides of the piece (dodecahedron minus a vertex) if its three vertices of degree 2 lie on the
    sides given by the bits of s; all 2^19 partitions are tried, one after the other in Gray code order"""
    inner = [p for p in dual(cap('a', 'b', 'c', 0)).values() if len(p) == 2]
    assert len(inner) == 27
    nbs = [[] for _ in range(19)]
    for a, b in inner:
        nbs[a].append(b)
        nbs[b].append(a)
    side, cut, best = [0]*19, 0, [0]*8
    for g in range(1, 1 << 19):
        v = (g & -g).bit_length()-1
        cut += sum(1 if side[w] == side[v] else -1 for w in nbs[v])
        side[v] ^= 1
        s = side[0]+2*side[1]+4*side[2]
        if cut > best[s]:
            best[s] = cut
    return best


best = best_in_piece()
print('piece: most edges for the 8 states of its ends:', best)
starts = {'triangle, 2 faces': [(0, 1, 2), (0, 2, 1)],
          'K4, 4 faces': [(0, 1, 2), (0, 2, 3), (0, 3, 1), (1, 3, 2)],
          'double pyramid, 6 faces': [f for i in range(3) for f in ((i, (i+1) % 3, 3), ((i+1) % 3, i, 4))]}
for name, F0 in starts.items():
    H, parts = fill(F0)
    check_sphere(H)
    N, R = len(neighbors(H)), len({v for f in F0 for v in f})
    G = {i: set() for i in range(len(H))}
    for a, b in dual(H).values():
        G[a].add(b)
        G[b].add(a)
    n = len(G)
    assert N == 19*R-36 and n == 2*N-4 == 38*(R-2) and all(len(G[v]) == 3 for v in G)
    assert not any(w in G[u] for v in G for u, w in combinations(sorted(G[v]), 2))                       # no triangle
    assert all(len(components(G, S)) == 1 for S in combinations(G, 2))                                   # 3-connected
    # largest cut: the edges between the pieces belong to the old edges; try all sides of all ends
    old, joins = {}, []
    for i, (a, b, c) in enumerate(F0):
        for j, e in enumerate((frozenset((a, b)), frozenset((b, c)), frozenset((c, a)))):
            if e in old:
                joins.append((*old[e], i, j))
            else:
                old[e] = (i, j)
    cut = 0
    for s in product(range(8), repeat=len(F0)):
        value = sum(best[x] for x in s)
        if value+len(joins) > cut:
            cut = max(cut, value+sum((s[a] >> i ^ s[b] >> j) & 1 for a, i, b, j in joins))
    print('%-24s n = %3d, edges %3d, largest bipartite subgraph %3d, 47n/38 = %d' % (name+':', n, 3*n//2, cut, 47*n//38))
    assert 38*cut == 47*n
