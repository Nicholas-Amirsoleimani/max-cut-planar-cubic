# The largest cut of a 3-connected planar cubic triangle-free graph, and T-joins in triangulations: formal proof in Lean 4

These files prove Theorems 1.1 and 1.2 of the paper [*The largest cut of a 3-connected planar cubic triangle-free graph and T-joins in triangulations*](../paper/main.pdf).

| name in `Challenge.lean` | what it says |
|---|---|
| `bipartite_subgraph` | **Theorem 1.1, lower bound.** Every 3-connected cubic planar triangle-free graph with n vertices has a bipartite subgraph with at least min(5n/4 − 1, 47n/38) edges. |
| `bipartite_subgraph_sharp` | **Theorem 1.1, examples.** For every k ≥ 1 there is such a graph with 38k vertices in which no bipartite subgraph has more than 47k edges. That the constant cannot be larger than 47/38 is due to Thomassen (2006). |
| `join_in_triangulation` | **Theorem 1.2.** In a plane triangulation with N vertices, every set T of an even number of vertices has a T-join with at most N/2 + max(0, λ − 4)/4 edges, where λ is the number of leaves contained in T. |

* **Complete:** no `sorry` outside `Challenge.lean`, no `native_decide`, no axiom of its own. Axioms used: `propext`, `Classical.choice`, `Quot.sound` (Lean's three standard ones).
* **To read the statements** only `Challenge.lean` is needed (about 120 lines: the definitions and the three theorems). The same definitions are in `MaxCut/Statement.lean`, where the proof uses them.
* **What "planar" means here.** Mathlib has no planar graphs. A graph is described together with a *rotation system*: for every vertex, the cyclic order in which the edges leave it. This determines the faces. A connected graph counts as planar if it has a rotation system with V − E + F = 2. That this is the same as being drawable in the plane without crossings is a classical theorem, which is not proved here.
* **Nothing is quoted without proof.** The paper uses a formula of Frank, Sebő, and Tardos (1984) for T-joins. The part of it that is needed is proved in `MaxCut/Fst*.lean`, for all finite connected graphs.
* **Checked:** on 24 December 2026, these files were built from nothing on a Mac and on Linux, exit code 0 both times (Mathlib's compiled files were trusted). Lean's separate checker (`leanchecker`) replayed all 37 modules, exit code 0 both times. On Linux, `lake comparator` accepted all three theorems, with three kernels: con-ron, nanoda, and Lean's own.
  A separate session of Claude (Anthropic) that had not written the files compared the definitions and the statements with the paper and tested the definitions in Lean: K₅ and K₃,₃ are not planar in this sense, the cube satisfies all hypotheses of the first theorem, and a triangulation with 14 vertices attains the bound of the third one. Claude wrote these files under the author's direction. No human expert has read the formal proof yet.

## The files, in an order for reading

| files | paper | content |
|---|---|---|
| `Challenge.lean` | Theorems 1.1, 1.2 | the statements, with a deliberate `sorry` in place of each proof |
| `Solution.lean` | | the same statements, proved from the folder `MaxCut` |
| `comparator.json`, `formalization.yaml` | | what `lake comparator` compares; sources, limits, state of review |
| `MaxCut/Statement`, `Defs` | Section 1 | the definitions |
| `MaxCut/Interface1`, `Interface2` | | the results that the parts below take from each other, in one place |
| `MaxCut/Euler*` | | Euler's formula for every set of edges of a connected plane graph (`euler_sub`) |
| `MaxCut/Planar*` | Lemma 2.1, the count in Lemma 2.2 | separating triangles, faces, 3-connectedness |
| `MaxCut/Fst*` | formula (2.1) | the inequality of Frank, Sebő, and Tardos |
| `MaxCut/Join*` | Lemmas 2.2 to 2.5 | Theorem 1.2 |
| `MaxCut/Leaves*` | Section 3 | a leaf has at least nine vertices if all degrees in it are at least 5 |
| `MaxCut/Cubic*` | Section 4 | the dual graph, cuts and T-joins, the lower bound in Theorem 1.1 |
| `MaxCut/Sharp*` | Section 4 | the examples in Theorem 1.1 |

## Build

Lean `v4.37.1` and Mathlib `v4.37.1`. Install [elan](https://github.com/leanprover/elan) and run this inside this folder:

```
lake exe cache get
lake build
```

This takes about a minute on a recent laptop, after the download. The only warnings to expect are the three about `sorry` in `Challenge.lean`.

To replay the proof with Lean's separate checker: `lake env leanchecker MaxCut Solution`. To compare statements and proofs: `lake comparator` (Linux, with `bubblewrap`). All files use Lean's module system.

## What is not in Lean

* The remarks in Section 5 of the paper, in particular that Theorem 1.2 is best possible.
* Statements about earlier work, and the tests by computer.
* Every sentence of the proof in the paper: in several places the formal proof goes another way (see `fidelity` in `formalization.yaml`).
