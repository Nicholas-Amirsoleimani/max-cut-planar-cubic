module

public import MaxCut.EulerBase
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Dynamics.PeriodicPts.Defs

/-! # Triangulations: the number of edges, and the walk around a triangle -/

@[expose] public section

namespace PlaneGraph.EulerProof
open SimpleGraph

variable {V : Type*} [Finite V]

/-- The number of darts, counted along the faces. -/
theorem card_dart_eq {G : SimpleGraph V} (R : Rotation G) (n : ℕ) (h : ∀ d, (R.face d).ncard = n) :
    Nat.card G.Dart = R.faces.ncard * n := by
  classical
  have := Fintype.ofFinite G.Dart
  have hf : (Finset.univ.image R.face : Set (Set G.Dart)) = R.faces := by
    simp [Rotation.faces]
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_image R.face Finset.univ, ← hf, Set.ncard_coe_finset]
  rw [Finset.sum_const_nat (m := n)]
  intro f hf
  obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hf
  rw [← h d, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  rw [face_eq_iff, mem_face]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

theorem card_dart_edges (G : SimpleGraph V) : Nat.card G.Dart = 2 * G.edgeSet.ncard := by
  classical
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, dart_card_eq_twice_card_edges, ← coe_edgeFinset,
    Set.ncard_coe_finset]

/-- A face with `n` darts is a closed walk with `n` steps. -/
theorem along_iterate {G : SimpleGraph V} (R : Rotation G) (d : G.Dart) :
    R.along^[(R.face d).ncard] d = d := by
  have hp : 0 < Function.minimalPeriod R.along d :=
    Function.minimalPeriod_pos_of_mem_periodicPts
      ((along_injective R).mem_periodicPts d)
  have : R.face d = (fun k => R.along^[k] d) '' Set.Iio (Function.minimalPeriod R.along d) := by
    ext e
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k % Function.minimalPeriod R.along d, Nat.mod_lt _ hp,
        Function.iterate_mod_minimalPeriod_eq⟩
    · rintro ⟨k, -, rfl⟩
      exact ⟨k, rfl⟩
  rw [this, Set.InjOn.ncard_image Function.iterate_injOn_Iio_minimalPeriod,
    ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
  exact Function.iterate_minimalPeriod

section
variable {H : SimpleGraph V} {R : Rotation H} (hH : IsTriangulation H R)
include hH

theorem edges_eq : H.edgeSet.ncard + 6 = 3 * Nat.card V := by
  have h1 := card_dart_eq R 3 hH.triangle
  have h2 := card_dart_edges H
  have h3 : Nat.card V + R.faces.ncard = H.edgeSet.ncard + 2 := hH.plane
  omega

theorem along_three (d : H.Dart) : R.along (R.along (R.along d)) = d := by
  have := along_iterate R d
  rwa [hH.triangle d] at this

end

end PlaneGraph.EulerProof
