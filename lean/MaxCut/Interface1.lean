module

public import MaxCut.FstCount
public import MaxCut.EulerSub
public import MaxCut.EulerTri
public import MaxCut.Planar

/-! # What the parts give each other, first layer

Proved in the files `Fst*`, `Euler*` and `Planar*`. -/

@[expose] public section

namespace PlaneGraph
variable {V : Type*} [Finite V]

/-- The half of the min-max theorem of Frank, Sebő and Tardos (1984) that is needed: some `T`-join is
not larger than half the number of odd components, summed over the classes of some partition. -/
theorem exists_join_partition (H : SimpleGraph V) (hH : H.Connected) (T : Set V) (hT : Even T.ncard) :
    ∃ F, IsJoin H T F ∧ ∃ P : Finset (Set V), IsPart P ∧ 2 * F.ncard ≤ ∑ X ∈ P, oddComps H T X :=
  FstProof.exists_join_partition H hH T hT

/-- Euler's formula for every set `A` of edges of a connected plane graph: the components of `(V, A)`,
and the components of the dual graph that are left if the edges in `A` are not crossed. -/
theorem euler_sub {G : SimpleGraph V} (hG : G.Connected) (R : Rotation G) (hR : R.IsPlane)
    (A : Set (Sym2 V)) (hA : A ⊆ G.edgeSet) :
    Nat.card (SimpleGraph.fromEdgeSet A).ConnectedComponent + A.ncard + 1 =
      Nat.card V + Nat.card (Quot (R.dualRel A)) :=
  EulerProof.euler_sub hG R hR A hA

section
variable {H : SimpleGraph V} {R : Rotation H} (hH : IsTriangulation H R)
include hH

theorem edges_eq : H.edgeSet.ncard + 6 = 3 * Nat.card V :=
  EulerProof.edges_eq hH

theorem along_three (d : H.Dart) : R.along (R.along (R.along d)) = d :=
  EulerProof.along_three hH d

theorem threeConnected : ThreeConnected H :=
  PlanarProof.threeConnected hH

/-- Lemma 2.1(a) of the paper. -/
theorem sides {S : Set V} (hS : S.ncard = 3) (hn : ¬ (H.induce Sᶜ).Connected) :
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → H.Adj x y) ∧
    ∃ K K', Disjoint K K' ∧ K ∪ K' = Sᶜ ∧ K.Nonempty ∧ K'.Nonempty ∧
      (∀ L, IsSide H S L ↔ L = K ∨ L = K') ∧ nbr H K = S ∧ nbr H K' = S :=
  PlanarProof.sides hH hS hn

/-- Lemma 2.1(b) of the paper, both directions: a triangle bounds a face if and only if it does not
separate. -/
theorem triangle_face {S : Set V} (hS : S.ncard = 3) (ha : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → H.Adj x y) :
    (H.induce Sᶜ).Connected ↔ ∃ d : H.Dart, S = {d.fst, d.snd, (R.along d).snd} :=
  PlanarProof.triangle_face hH hS ha

/-- The count in Lemma 2.2 of the paper, for any set of components of `H - X`. -/
theorem count {X : Set V} (hX : 3 ≤ X.ncard) {𝒦 : Set (Set V)} (h𝒦 : ∀ K ∈ 𝒦, IsSide H X K) :
    2 * 𝒦.ncard + 4 ≤ 2 * X.ncard + {K ∈ 𝒦 | (nbr H K).ncard = 3}.ncard :=
  PlanarProof.count hH hX h𝒦

/-- A planar graph with at least three vertices has at most `3 n - 6` edges, for the subgraph on `Y`. -/
theorem edges_le {Y : Set V} (hY : 3 ≤ Y.ncard) :
    {e ∈ H.edgeSet | ∀ v ∈ e, v ∈ Y}.ncard + 6 ≤ 3 * Y.ncard :=
  PlanarProof.edges_le hH hY

end

end PlaneGraph
