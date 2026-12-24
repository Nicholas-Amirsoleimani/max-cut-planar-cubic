module

public import MaxCut.JoinMain
public import MaxCut.LeavesNine

/-! # What the parts give each other, second layer

Proved in the files `Join*` and `Leaves*`. -/

@[expose] public section

namespace PlaneGraph

/-- Theorem 1.2 of the paper. -/
theorem join_bound {V : Type*} [Finite V] {H : SimpleGraph V} {R : Rotation H}
    (hH : IsTriangulation H R) (T : Set V) (hT : Even T.ncard) :
    ∃ F, IsJoin H T F ∧ 4 * F.ncard ≤ 2 * Nat.card V + (leavesIn H T - 4) :=
  JoinProof.join_bound hH T hT

variable {V : Type*} [Finite V] {H : SimpleGraph V} {R : Rotation H} (hH : IsTriangulation H R)
include hH

/-- Lemma 3.1(c) of the paper. -/
theorem leaves_disjoint {A B : Set V} (hA : IsLeaf H A) (hB : IsLeaf H B) (hAB : A ≠ B) :
    Disjoint A B :=
  LeavesProof.leaves_disjoint hH hA hB hAB

/-- Lemma 3.2 of the paper. -/
theorem leaf_nine {A : Set V} (hA : IsLeaf H A) (hd : ∀ v ∈ A, 5 ≤ (H.neighborSet v).ncard) :
    9 ≤ A.ncard :=
  LeavesProof.leaf_nine hH hA hd

/-- Lemma 3.3 of the paper. -/
theorem leaves_room (𝒜 : Finset (Set V)) (h𝒜 : ∀ A ∈ 𝒜, IsLeaf H A) :
    𝒜.card + 4 + 2 * ∑ A ∈ 𝒜, A.ncard ≤ 2 * Nat.card V :=
  LeavesProof.leaves_room hH 𝒜 h𝒜

end PlaneGraph
