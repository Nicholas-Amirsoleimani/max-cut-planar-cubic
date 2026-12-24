"""Writes the two figures of the paper to paper/figs/.  The styles are defined in main.tex."""
import os
from math import cos, pi, sin
from triangulations import cap, edges, two_classes

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'paper', 'figs')


def num(x):
    s = '%.3f' % x
    return s.rstrip('0').rstrip('.')


class Pic:
    def __init__(self, scale, dx=0, dy=0):
        self.k, self.dx, self.dy, self.out = scale, dx, dy, []

    def at(self, p, off=(0, 0)):
        return '(%s,%s)' % (num(self.k*p[0]+self.dx+off[0]), num(self.k*p[1]+self.dy+off[1]))

    def path(self, style, pts, closed=False, cmd='draw'):
        self.out.append(r'\%s[%s] %s%s;' % (cmd, style, ' -- '.join(map(self.at, pts)), ' -- cycle' if closed else ''))

    def node(self, style, p, text='', off=(0, 0)):
        self.out.append(r'\node[%s] at %s {%s};' % (style, self.at(p, off), text))


def save(name, pics):
    with open(os.path.join(OUT, name), 'w') as f:
        f.write('% written by programs/figures.py; do not edit\n\\begin{tikzpicture}\n'+'\n'.join(x for p in pics for x in p.out)+'\n\\end{tikzpicture}\n')


def polar(r, angle):
    return (r*cos(angle*pi/180), r*sin(angle*pi/180))


# ---- Figure 1: two big classes
faces, X, Y, T = two_classes()
place = {'x1': (0, 0), 'x2': (11, 0), 'x3': (5.5, 8.2), 'x4': (5.5, 6), 'y1': (5.5, .8), 'y2': (4.1, 3.7), 'y3': (6.9, 3.7), 'y4': (5.5, 2.75),
         'z1': (5.5, 10), 'z2': (4.35, 5.55), 'z3': (6.65, 5.55), 'z4': (5.03, 2.45), 'z5': (5.5, 3.36), 'z6': (5.97, 2.45)}
join = [('z1', 'x3'), ('x3', 'z2'), ('z3', 'x4'), ('x4', 'y2'), ('y2', 'z4'), ('z5', 'y4'), ('y4', 'z6')]
assert all(sum(v in e for e in join) % 2 == (v in T) for v in place) and all(frozenset(e) in edges(faces) for e in join)
A = Pic(0.8)
A.path('shade', [place[v] for v in ('x1', 'x2', 'x4')], True, 'fill')
for e in sorted(edges(faces), key=sorted):
    a, b = sorted(e)
    A.path('edge' if (a, b) not in join and (b, a) not in join else 'joinedge', [place[a], place[b]])
for v, p in place.items():
    A.node('bc' if v in X else 'gc' if v in Y else 'wc', p)
save('fig_classes.tex', [A])

# ---- Figure 2: the icosahedron without a face, and the dodecahedron without a vertex
CORNERS = ('a', 'b', 'c')
C = cap(*CORNERS, 0)
place = {'a': polar(3, 90), 'b': polar(3, 210), 'c': polar(3, 330)}
kind = {'a': 'bc', 'b': 'bc', 'c': 'bc'}
for i in range(3):
    place[0, 'w', i], place[0, 'u', i], place[0, 'p', i] = polar(1.02, 150+120*i), polar(1.25, 90+120*i), polar(.42, 150+120*i)
    kind[0, 'w', i] = kind[0, 'u', i] = 'wc'
    kind[0, 'p', i] = 'gc'
w, u, p = ([(0, x, i) for i in range(3)] for x in 'wup')
join = {frozenset(e) for e in (('a', u[0]), (w[0], u[1]), (w[1], u[2]), (w[2], p[2]), (p[0], p[1]))}
assert join <= edges(C) and all(sum(v in e for e in join) % 2 for v in place if v not in CORNERS)
A = Pic(1)
for e in sorted(edges(C), key=lambda e: sorted(map(str, e))):
    A.path('joinedge' if e in join else 'edge', [place[v] for v in sorted(e, key=str)])
for v, q in place.items():
    A.node(kind[v], q)
for v, off in (('a', (0, .22)), ('b', (-.2, -.1)), ('c', (.2, -.1))):
    A.node('lab', place[v], '$%s$' % v, off)
A.node('lab', (0, -2.6), '(a)')

middle = {}                                              # places for the 19 vertices of the dual graph, by the type of the face
for f in C:
    angle = [90, 210, 330]
    t = ''.join(sorted('s' if v in CORNERS else v[1] for v in f))
    center = [sum(place[v][k] for v in f)/3 for k in (0, 1)]
    if t == 'ssw':
        q = polar(2.25, 150+120*w.index([v for v in f if v not in CORNERS][0]))
    elif t == 'suw':
        i, j = [v for v in f if v[1:2] == ('u',)][0][2], [v for v in f if v[1:2] == ('w',)][0][2]
        q = polar(2.1, 90+120*i+(22 if i == j else -22))
    elif t == 'puw':
        i, j = [v for v in f if v[1] == 'u'][0][2], [v for v in f if v[1] == 'w'][0][2]
        q = polar(1.4, 150+120*j+(-20 if i == j else 20))
    elif t == 'ppu':
        q = polar(.8, 90+120*[v for v in f if v[1] == 'u'][0][2])
    else:
        q = (0, 0)
    middle[f] = q
B = Pic(1, 7.2, .5)
on = {}
for f in C:
    for e in sorted(edges([f]), key=lambda e: sorted(map(str, e))):
        on.setdefault(e, []).append(f)
kept = [fs for e, fs in on.items() if len(fs) == 2 and e not in join]
color, todo = {C[-1]: 0}, [C[-1]]                        # the two sides of the bipartite graph that remains
while todo:
    f = todo.pop()
    for fs in kept:
        if f in fs:
            g = fs[fs[0] == f]
            if g not in color:
                color[g] = 1-color[f]
                todo.append(g)
            assert color[g] != color[f]
assert len(color) == 19
for e, fs in on.items():
    if len(fs) == 2:
        B.path('gone' if e in join else 'edge', [middle[f] for f in fs])
    else:
        q = middle[fs[0]]
        B.path('edge', [q, (1.2*q[0], 1.2*q[1])])
for f, q in middle.items():
    B.node(('bc', 'wc')[color[f]], q)
B.node('lab', (0, -3.1), '(b)')
save('fig_piece.tex', [A, B])
