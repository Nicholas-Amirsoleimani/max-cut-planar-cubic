module

public import MaxCut.CubicMain
public import MaxCut.SharpMain
public import MaxCut.JoinMain

/-!
# The proved statements

`Challenge.lean` states the three theorems with nothing but Mathlib and the definitions they need. Here the same
statements are derived from the proofs in the folder `MaxCut`.
-/

@[expose] public section

open PlaneGraph

/-- **Large bipartite subgraphs** (Theorem 1.1 of the paper, lower bound).  Every 3-connected cubic
planar triangle-free graph with `n` vertices has a bipartite subgraph with at least
`min (5 n / 4 - 1, 47 n / 38)` edges. -/
theorem bipartite_subgraph {V : Type} [Fintype V] (G : SimpleGraph V)
    (hc : ThreeConnected G) (hd : ∀ v, (G.neighborSet v).ncard = 3)
    (hp : IsConnectedPlanar G) (ht : G.CliqueFree 3) :
    ∃ B ≤ G, B.Colorable 2 ∧
      min (5 / 4 * (Fintype.card V : ℚ) - 1) (47 / 38 * (Fintype.card V : ℚ)) ≤ B.edgeSet.ncard :=
  CubicProof.bipartite_subgraph G hc hd hp ht

/-- **The constant 47/38 is best possible** (Theorem 1.1 of the paper, second part; the constant is
due to Thomassen).  For every `k ≥ 1` there is a 3-connected cubic planar triangle-free graph with
`38 k` vertices in which no bipartite subgraph has more than `47 k` edges. -/
theorem bipartite_subgraph_sharp (k : ℕ) (hk : 1 ≤ k) :
    ∃ G : SimpleGraph (Fin (38 * k)), ThreeConnected G ∧ (∀ v, (G.neighborSet v).ncard = 3) ∧
      IsConnectedPlanar G ∧ G.CliqueFree 3 ∧ ∀ B ≤ G, B.Colorable 2 → B.edgeSet.ncard ≤ 47 * k :=
  SharpProof.bipartite_subgraph_sharp k hk

/-- **Joins in triangulations** (Theorem 1.2 of the paper).  In a plane triangulation with `N`
vertices, every set `T` of an even number of vertices has a `T`-join with at most
`N / 2 + max (0, l - 4) / 4` edges, where `l` is the number of leaves contained in `T`. -/
theorem join_in_triangulation {V : Type} [Fintype V] (H : SimpleGraph V) (R : Rotation H)
    (hH : IsTriangulation H R) (T : Set V) (hT : Even T.ncard) :
    ∃ F, IsJoin H T F ∧
      (F.ncard : ℚ) ≤ (Fintype.card V : ℚ) / 2 + max 0 ((leavesIn H T : ℚ) - 4) / 4 :=
  JoinProof.join_in_triangulation H R hH T hT
