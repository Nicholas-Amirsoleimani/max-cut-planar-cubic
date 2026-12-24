module

public import MaxCut.Statement
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Fintype.BigOperators

/-! # The examples: cubic plane graphs described by an involution of the half-edges

A half-edge is a pair `(x, i)` of a vertex and a number `i : Fin 3`; the numbers give the cyclic order
around the vertex.  The involution `σ` sends a half-edge to the other half of its edge. -/

@[expose] public section

namespace PlaneGraph.SharpProof

/-- A cubic graph without loops and parallel edges, with a cyclic order at every vertex. -/
structure CMap (V : Type*) where
  σ : V × Fin 3 → V × Fin 3
  inv : ∀ h, σ (σ h) = h
  inj : ∀ x i j, (σ (x, i)).1 = (σ (x, j)).1 → i = j
  loop : ∀ h, (σ h).1 ≠ h.1

namespace CMap
variable {V : Type*} (M : CMap V)

/-- the graph -/
def graph : SimpleGraph V where
  Adj x y := ∃ i, (M.σ (x, i)).1 = y
  symm := ⟨by
    rintro x _ ⟨i, rfl⟩
    exact ⟨(M.σ (x, i)).2, by simp [M.inv]⟩⟩
  loopless := ⟨by
    rintro x ⟨i, h⟩
    exact M.loop (x, i) h⟩

theorem adj_iff (x y : V) : M.graph.Adj x y ↔ ∃ i, (M.σ (x, i)).1 = y := Iff.rfl

/-- the dart that belongs to a half-edge -/
def dartFun (h : V × Fin 3) : M.graph.Dart := ⟨(h.1, (M.σ h).1), ⟨h.2, rfl⟩⟩

theorem dartFun_bijective : Function.Bijective M.dartFun := by
  constructor
  · rintro ⟨x, i⟩ ⟨y, j⟩ h
    have h1 : x = y := congrArg (fun d : M.graph.Dart => d.fst) h
    subst h1
    have h2 : (M.σ (x, i)).1 = (M.σ (x, j)).1 := congrArg (fun d : M.graph.Dart => d.snd) h
    rw [M.inj x i j h2]
  · rintro ⟨⟨x, y⟩, ⟨i, h⟩⟩
    refine ⟨(x, i), ?_⟩
    apply SimpleGraph.Dart.ext
    exact Prod.ext rfl h

/-- darts and half-edges -/
noncomputable def dart : V × Fin 3 ≃ M.graph.Dart := Equiv.ofBijective _ M.dartFun_bijective

theorem dart_fst (h : V × Fin 3) : (M.dart h).fst = h.1 := rfl
theorem dart_snd (h : V × Fin 3) : (M.dart h).snd = (M.σ h).1 := rfl

theorem dart_symm (h : V × Fin 3) : (M.dart h).symm = M.dart (M.σ h) := by
  apply SimpleGraph.Dart.ext
  change ((M.σ h).1, h.1) = ((M.σ h).1, (M.σ (M.σ h)).1)
  rw [M.inv]

theorem ncard_neighborSet (x : V) : (M.graph.neighborSet x).ncard = 3 := by
  have h : M.graph.neighborSet x = Set.range (fun i => (M.σ (x, i)).1) := by
    ext y; exact Iff.rfl
  rw [h, Set.ncard_range_of_injective (fun i j hij => M.inj x i j hij)]
  simp

/-- the next half-edge at a vertex -/
def turn (V : Type*) : Equiv.Perm (V × Fin 3) := (Equiv.refl V).prodCongr (Equiv.addRight 1)

theorem turn_apply (h : V × Fin 3) : turn V h = (h.1, h.2 + 1) := rfl

/-- the rotation system -/
noncomputable def rot : Rotation M.graph where
  next := M.dart.symm.trans ((turn V).trans M.dart)
  fst_next d := by
    obtain ⟨h, rfl⟩ := M.dart.surjective d
    simp [dart_fst, turn_apply]
  sameCycle d e hde := by
    obtain ⟨⟨x, i⟩, rfl⟩ := M.dart.surjective d
    obtain ⟨⟨y, j⟩, rfl⟩ := M.dart.surjective e
    have hxy : x = y := hde
    subst hxy
    set f : Equiv.Perm M.graph.Dart := M.dart.symm.trans ((turn V).trans M.dart) with hf
    have step : ∀ i, f.SameCycle (M.dart (x, i)) (M.dart (x, i + 1)) := by
      intro i
      have : f (M.dart (x, i)) = M.dart (x, i + 1) := by simp [hf, turn_apply]
      rw [← this]
      exact Equiv.Perm.SameCycle.rfl.apply_right
    have h3 : j = i ∨ j = i + 1 ∨ j = i + 1 + 1 := by
      have : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 1 + 1 := by decide
      exact this i j
    rcases h3 with rfl | rfl | rfl
    · exact Equiv.Perm.SameCycle.rfl
    · exact step i
    · exact (step i).trans (step _)

/-- the half-edge that follows on the boundary of a face -/
def phi (h : V × Fin 3) : V × Fin 3 := ((M.σ h).1, (M.σ h).2 + 1)

theorem along_dart (h : V × Fin 3) : M.rot.along (M.dart h) = M.dart (M.phi h) := by
  rw [Rotation.along, dart_symm]
  change M.dart (turn V (M.dart.symm (M.dart (M.σ h)))) = _
  rw [Equiv.symm_apply_apply]; rfl

theorem iterate_dart (h : V × Fin 3) (n : ℕ) :
    M.rot.along^[n] (M.dart h) = M.dart (M.phi^[n] h) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, along_dart, ih]

/-- `phi` as a permutation -/
def phiPerm : Equiv.Perm (V × Fin 3) := (Function.Involutive.toPerm M.σ M.inv).trans (turn V)

theorem phiPerm_apply (h : V × Fin 3) : M.phiPerm h = M.phi h := rfl

theorem face_eq_of_iterate [Finite V] {h h' : V × Fin 3} {n : ℕ} (e : M.phi^[n] h = h') :
    M.rot.face (M.dart h) = M.rot.face (M.dart h') := by
  have hid : ∃ N, 0 < N ∧ M.phi^[N] = id := by
    refine ⟨orderOf M.phiPerm, orderOf_pos _, ?_⟩
    have h1 : (⇑M.phiPerm)^[orderOf M.phiPerm] = id := by
      rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl
    exact h1
  obtain ⟨N, hN, hid⟩ := hid
  have hback : M.phi^[N * n - n] h' = h := by
    have hle : n ≤ N * n := Nat.le_mul_of_pos_left n hN
    rw [← e, ← Function.iterate_add_apply, Nat.sub_add_cancel hle, Function.iterate_mul, hid]
    simp
  ext d
  simp only [Rotation.face, Set.mem_ofPred_eq, iterate_dart]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + (N * n - n), by rw [Function.iterate_add_apply, hback, hk]⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + n, by rw [Function.iterate_add_apply, e, hk]⟩

/-- The number of faces, from a labelling of the half-edges. -/
theorem faces_ncard [Finite V] {F : Type*} (Φ : V × Fin 3 → F) (rep : F → V × Fin 3)
    (h1 : ∀ h, Φ (M.phi h) = Φ h) (h2 : ∀ y, Φ (rep y) = y)
    (h3 : ∀ h, ∃ n, M.phi^[n] h = rep (Φ h)) : M.rot.faces.ncard = Nat.card F := by
  have hrange : M.rot.faces = Set.range (fun y => M.rot.face (M.dart (rep y))) := by
    ext s
    constructor
    · rintro ⟨d, rfl⟩
      obtain ⟨h, rfl⟩ := M.dart.surjective d
      obtain ⟨n, hn⟩ := h3 h
      exact ⟨Φ h, (M.face_eq_of_iterate hn).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, rfl⟩
  have hinv : ∀ n h, Φ (M.phi^[n] h) = Φ h := by
    intro n
    induction n with
    | zero => intro h; rfl
    | succ n ih => intro h; rw [Function.iterate_succ_apply, ih, h1]
  rw [hrange]
  apply Set.ncard_range_of_injective
  intro y y' hy
  have hm : M.dart (rep y') ∈ M.rot.face (M.dart (rep y)) := by
    change M.rot.face (M.dart (rep y)) = M.rot.face (M.dart (rep y')) at hy
    rw [hy]; exact ⟨0, rfl⟩
  obtain ⟨n, hn⟩ := hm
  rw [iterate_dart] at hn
  have := M.dart.injective hn
  rw [← h2 y, ← h2 y', ← this, hinv]

theorem edges_ncard [Finite V] : 2 * M.graph.edgeSet.ncard = 3 * Nat.card V := by
  classical
  have := Fintype.ofFinite V
  have : Fintype M.graph.Dart := Fintype.ofFinite _
  have h1 := M.graph.dart_card_eq_twice_card_edges
  have h2 : Fintype.card M.graph.Dart = Nat.card V * 3 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr M.dart, Nat.card_prod]; simp
  have h3 : M.graph.edgeSet.ncard = M.graph.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  rw [h3]
  have h4 : Fintype.card M.graph.Dart = 2 * M.graph.edgeFinset.card := by
    convert h1
  omega

/-- The number of edges of a subgraph with a proper coloring. -/
theorem sub_edges [Fintype V] {α : Type*} [DecidableEq α] (B : SimpleGraph V) (hB : B ≤ M.graph)
    (C : V → α) (hC : ∀ x y, B.Adj x y → C x ≠ C y) :
    2 * B.edgeSet.ncard ≤ ∑ h : V × Fin 3, if C h.1 = C (M.σ h).1 then 0 else 1 := by
  classical
  have : Fintype B.Dart := Fintype.ofFinite _
  have h1 : Fintype.card B.Dart = 2 * B.edgeFinset.card := by
    convert B.dart_card_eq_twice_card_edges
  have h3 : B.edgeSet.ncard = B.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  rw [h3, ← h1]
  have h4 : (∑ h : V × Fin 3, if C h.1 = C (M.σ h).1 then 0 else 1) =
      (Finset.univ.filter (fun h : V × Fin 3 => ¬ C h.1 = C (M.σ h).1)).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro h _
    by_cases hh : C h.1 = C (M.σ h).1 <;> simp [hh]
  rw [h4]
  let g : B.Dart → V × Fin 3 := fun d => M.dart.symm ⟨d.toProd, hB d.adj⟩
  have hg : ∀ d, M.dart (g d) = ⟨d.toProd, hB d.adj⟩ := fun d => Equiv.apply_symm_apply _ _
  apply Finset.card_le_card_of_injOn (s := Finset.univ) g
  · intro d _
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    have e1 : (g d).1 = d.fst := congrArg (fun d : M.graph.Dart => d.fst) (hg d)
    have e2 : (M.σ (g d)).1 = d.snd := congrArg (fun d : M.graph.Dart => d.snd) (hg d)
    rw [e1, e2]
    exact hC _ _ d.adj
  · intro d _ d' _ h
    have := (hg d).symm.trans ((congrArg M.dart h).trans (hg d'))
    apply SimpleGraph.Dart.ext
    exact congrArg (fun d : M.graph.Dart => d.toProd) this

end CMap

end PlaneGraph.SharpProof
