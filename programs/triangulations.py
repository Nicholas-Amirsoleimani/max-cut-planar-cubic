"""What the programs share. A triangulation of the sphere is a list of faces (a, b, c), all oriented in the same way."""


def edges(faces):
    return {frozenset(e) for a, b, c in faces for e in ((a, b), (b, c), (c, a))}


def neighbors(faces):
    nb = {}
    for e in edges(faces):
        a, b = e
        nb.setdefault(a, set()).add(b)
        nb.setdefault(b, set()).add(a)
    return nb


def check_sphere(faces):
    """simple triangulation of the sphere: every directed edge lies on one face, the faces at every vertex form one ring, V - E + F = 2"""
    nxt = {}
    for a, b, c in faces:
        for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
            assert (x, y) not in nxt
            nxt[x, y] = z
    assert all((y, x) in nxt for x, y in nxt)
    nb = neighbors(faces)
    for v in nb:
        start = w = min(nb[v], key=str)
        ring = 0
        while True:
            w = nxt[v, w]
            ring += 1
            if w == start:
                break
        assert ring == len(nb[v])
    assert len(nb)-len(edges(faces))+len(faces) == 2


def cap(a, b, c, name):
    """the 19 faces that fill the triangle abc with the icosahedron minus a face; new vertices (name, letter, i).
    'w', i: joined to two of a, b, c;  'u', i: joined to one of them;  'p', i: joined to none.  The first three faces contain ab, bc, ca."""
    s = (a, b, c)
    w, u, p = ([(name, x, i) for i in range(3)] for x in 'wup')
    f = [(s[i], s[(i+1) % 3], w[i]) for i in range(3)]
    for i in range(3):                                   # w[i] lies at the side s[i] s[i+1], u[i] at the corner s[i]
        j = (i+1) % 3
        f += [(s[i], w[i], u[i]), (s[j], u[j], w[i]), (w[i], p[i], u[i]), (w[i], u[j], p[i]), (u[j], p[j], p[i])]
    return f+[(p[0], p[1], p[2])]


def fill(faces):
    """the triangulation in which every face is filled in this way, and its faces sorted by the old faces"""
    parts = [cap(a, b, c, i) for i, (a, b, c) in enumerate(faces)]
    return [f for part in parts for f in part], parts


def components(nb, removed):
    """the components of the graph without the vertices in removed"""
    left, out = set(nb)-set(removed), []
    while left:
        comp, todo = set(), [next(iter(left))]
        while todo:
            v = todo.pop()
            if v not in comp:
                comp.add(v)
                todo += [w for w in nb[v] if w in left and w not in comp]
        left -= comp
        out.append(frozenset(comp))
    return out


def two_classes():
    """the triangulation of Figure 1: its faces, the two big classes and T"""
    f = [('x1', 'x2', 'y1'), ('x1', 'y1', 'y2'), ('x1', 'y2', 'x4'), ('x4', 'y2', 'y3'), ('x4', 'y3', 'x2'), ('x2', 'y3', 'y1')]
    singles = {'z1': ('x1', 'x3', 'x2'), 'z2': ('x1', 'x4', 'x3'), 'z3': ('x2', 'x3', 'x4'),
               'z4': ('y1', 'y4', 'y2'), 'z5': ('y2', 'y4', 'y3'), 'z6': ('y1', 'y3', 'y4')}
    for z, (a, b, c) in singles.items():
        f += [(a, b, z), (b, c, z), (c, a, z)]
    return f, {'x1', 'x2', 'x3', 'x4'}, {'y1', 'y2', 'y3', 'y4'}, set(singles)
