module

public import MaxCut.PlanarCore
public import MaxCut.EulerSub
public import MaxCut.EulerTri

/-! # Planar part, 5: the theorems of the interface

`Tri.of` uses `euler_sub` and `along_three` of the files `Euler*`. -/

@[expose] public section

namespace PlaneGraph.PlanarProof
open SimpleGraph
variable {V : Type*} [Finite V]

theorem Tri.of {H : SimpleGraph V} {R : Rotation H} (hH : IsTriangulation H R) : Tri H R where
  connected := hH.connected
  four := hH.four
  three := EulerProof.along_three hH
  euler := EulerProof.euler_sub hH.connected R hH.plane

section
variable {H : SimpleGraph V} {R : Rotation H} (hH : IsTriangulation H R)
include hH

theorem threeConnected : ThreeConnected H := (Tri.of hH).threeConnected

/-- Lemma 2.1(a) of the paper. -/
theorem sides {S : Set V} (hS : S.ncard = 3) (hn : ¬ (H.induce Sᶜ).Connected) :
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → H.Adj x y) ∧
    ∃ K K', Disjoint K K' ∧ K ∪ K' = Sᶜ ∧ K.Nonempty ∧ K'.Nonempty ∧
      (∀ L, IsSide H S L ↔ L = K ∨ L = K') ∧ nbr H K = S ∧ nbr H K' = S :=
  (Tri.of hH).sides hS hn

/-- Lemma 2.1(b) of the paper, both directions: a triangle bounds a face if and only if it does not
separate. -/
theorem triangle_face {S : Set V} (hS : S.ncard = 3) (ha : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → H.Adj x y) :
    (H.induce Sᶜ).Connected ↔ ∃ d : H.Dart, S = {d.fst, d.snd, (R.along d).snd} :=
  (Tri.of hH).triangle_face hS ha

/-- The count in Lemma 2.2 of the paper, for any set of components of `H - X`. -/
theorem count {X : Set V} (hX : 3 ≤ X.ncard) {𝒦 : Set (Set V)} (h𝒦 : ∀ K ∈ 𝒦, IsSide H X K) :
    2 * 𝒦.ncard + 4 ≤ 2 * X.ncard + {K ∈ 𝒦 | (nbr H K).ncard = 3}.ncard :=
  (Tri.of hH).count hX h𝒦

/-- A planar graph with at least three vertices has at most `3 n - 6` edges, for the subgraph on `Y`. -/
theorem edges_le {Y : Set V} (hY : 3 ≤ Y.ncard) :
    {e ∈ H.edgeSet | ∀ v ∈ e, v ∈ Y}.ncard + 6 ≤ 3 * Y.ncard :=
  (Tri.of hH).edges_le hY

end

end PlaneGraph.PlanarProof
