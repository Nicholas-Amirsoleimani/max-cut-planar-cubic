# The largest cut of a 3-connected planar cubic triangle-free graph, and T-joins in triangulations

Take a graph in which exactly three edges meet at every vertex. How many of its edges can you always keep if the rest has to be *bipartite*, that is, if the vertices can be colored black and white so that every edge you keep joins a black vertex and a white one?

This repository contains a short paper on this question for graphs that can be drawn in the plane without crossings, have no triangles, and stay connected when any two vertices are removed. If such a graph has n vertices, it has 3n/2 edges.

- **The bound.** At least min(5n/4 − 1, 47n/38) edges can be kept, that is, 47n/38 edges if n ≥ 76.
- **It cannot be improved for infinitely many n.** For every multiple n of 38 there is such a graph in which no more than 47n/38 edges can be kept.

That the constant cannot be larger than 47/38 was shown by Carsten Thomassen in 2006 with a class of examples; he also proved a lower bound with 29/24 = 1.208… in place of 47/38 = 1.236… Qing Cui and Jian Wang raised this to 39/32 = 1.218… in 2009. The paper closes the gap for these graphs. We are not aware of an earlier proof.

The proof looks at the dual graph, a triangulation of the plane with N = n/2 + 2 vertices. There the question becomes one about *T-joins*: given a set T of an even number of vertices, find as few edges as possible such that T consists of the vertices that lie on an odd number of these edges. The second theorem of the paper says that N/2 + max(0, λ − 4)/4 edges are always enough, where λ counts the innermost sides of separating triangles that are contained in T.

I came across this while working on the art gallery problem, the question how many guards are always enough to see a whole polygon; see my [paper on Shermer's conjecture](https://github.com/Nicholas-Amirsoleimani/shermer-conjecture-orthogonal).

> **Preprint, 24 December 2026.** The paper has not been peer reviewed, and no human expert has checked it yet. Both theorems are verified in the proof assistant Lean 4; [`lean/README.md`](lean/README.md) says what exactly is verified. Claude (Anthropic) was used throughout the work; see the note at the end of the paper. If you find an error, please open an issue.

| Folder | Content |
|---|---|
| [`paper/`](paper/main.pdf) | The paper (8 pages) with its LaTeX source |
| [`lean/`](lean/README.md) | The formal proof in Lean 4 with Mathlib |
| `programs/` | Programs that check the theorems on small graphs and draw the figures |

## The programs

They work with whole numbers only (except for the places of the points in the figures) and need Python 3 and a C++ compiler, no other packages.

```
python3 programs/check_examples.py   # Figure 1, and the graphs of Section 4 with n = 38, 76, 114 (a few seconds)
python3 programs/figures.py          # rewrites the two figure files in paper/figs/

c++ -O2 -std=c++17 -o check_triangulations programs/check_triangulations.cpp
./check_triangulations 11            # both theorems for all triangulations with at most 11 vertices (seconds); 13 takes minutes
./check_triangulations 12 1          # a control: a wrong statement (1, 2 or 3) is checked instead, and violations must appear
```

`triangulations.py` holds what the Python programs share. The proofs do not depend on the programs.

To build the paper: `tectonic paper/main.tex`, or `pdflatex`, `bibtex`, then `pdflatex` twice, inside `paper/`.

## License

The paper (text and figures in `paper/`) is under [CC BY 4.0](LICENSE-paper). The programs and the formal proof (`programs/`, `lean/`) are under the [Apache License 2.0](LICENSE).
