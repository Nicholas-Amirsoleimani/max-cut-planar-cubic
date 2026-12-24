module

public import MaxCut.Statement
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Common definitions of the proof -/

@[expose] public section

namespace PlaneGraph
variable {V : Type*}

/-- The vertices outside `K` that have a neighbor in `K`. -/
def nbr (H : SimpleGraph V) (K : Set V) : Set V := {v | v ∉ K ∧ ∃ u ∈ K, H.Adj u v}

/-- The number of components of `H - X` with an odd number of vertices in `T`.
(`IsSide H X K` says for every set `X` that `K` is a component of `H - X`.) -/
noncomputable def oddComps (H : SimpleGraph V) (T X : Set V) : ℕ :=
  {K | IsSide H X K ∧ Odd (K ∩ T).ncard}.ncard

/-- `P` is a partition of the vertex set into nonempty classes. -/
def IsPart (P : Finset (Set V)) : Prop := ∅ ∉ P ∧ ∀ v, ∃! X, X ∈ P ∧ v ∈ X

/-- Two faces are related if they lie on both sides of an edge that does not belong to `A`. -/
def Rotation.dualRel {G : SimpleGraph V} (R : Rotation G) (A : Set (Sym2 V)) (f f' : R.faces) : Prop :=
  ∃ d : G.Dart, d.edge ∉ A ∧ R.face d = f ∧ R.face d.symm = f'

end PlaneGraph
