module

public import MaxCut.CubicFace
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.CharP.Two

/-! # Cuts and even faces

If every face of a connected plane graph has an even number of darts whose edges have the value `1`
under a function `b` with values in `ZMod 2`, then these edges form a cut.  The proof counts dimensions. -/

@[expose] public section

namespace PlaneGraph.CubicProof
open SimpleGraph

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section matrix
variable {E X : Type*} [Fintype E] [Fintype X] [DecidableEq X]

/-- The incidence matrix over `ZMod 2` of a graph with edges `E`, the edge `e` having ends `a e`, `a' e`. -/
def inc (a a' : E → X) : Matrix E X (ZMod 2) :=
  fun e x => (if a e = x then 1 else 0) + (if a' e = x then 1 else 0)

omit [Fintype E] in
theorem inc_mulVec (a a' : E → X) (h : X → ZMod 2) (e : E) :
    (inc a a').mulVec h e = h (a e) + h (a' e) := by
  simp [Matrix.mulVec, dotProduct, inc, add_mul, Finset.sum_add_distrib]

theorem inc_rank [Nonempty X] (a a' : E → X)
    (hc : ∀ h : X → ZMod 2, (∀ e, h (a e) = h (a' e)) → ∀ x y, h x = h y) :
    (inc a a').rank + 1 = Fintype.card X := by
  have h1 := (inc a a').mulVecLin.finrank_range_add_finrank_ker
  have h2 : LinearMap.ker (inc a a').mulVecLin = Submodule.span (ZMod 2) {fun _ => (1 : ZMod 2)} := by
    ext h
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton, Matrix.mulVecLin_apply]
    constructor
    · intro hh
      have h3 := hc h (fun e => by
        have := congrFun hh e
        rw [inc_mulVec] at this
        exact CharTwo.add_eq_zero.1 this)
      refine ⟨h (Classical.arbitrary X), ?_⟩
      ext x
      simp [h3 x (Classical.arbitrary X)]
    · rintro ⟨c, rfl⟩
      ext e
      rw [inc_mulVec]
      simp [CharTwo.add_self_eq_zero]
  have h3 : Module.finrank (ZMod 2) (LinearMap.ker (inc a a').mulVecLin) = 1 := by
    rw [h2]
    apply finrank_span_singleton
    intro h
    have := congrFun h (Classical.arbitrary X)
    simp at this
  rw [h3, Module.finrank_fintype_fun_eq_card, Matrix.finrank_range_mulVecLin] at h1
  exact h1

/-- Two incidence matrices that are orthogonal and whose ranks add up to the number of edges. -/
theorem exact_of_rank {Y : Type*} [Fintype Y] [DecidableEq Y] (N : Matrix E X (ZMod 2))
    (M : Matrix E Y (ZMod 2)) (h0 : M.transpose * N = 0) (hr : N.rank + M.rank = Fintype.card E)
    (b : E → ZMod 2) (hb : M.transpose.mulVec b = 0) : ∃ g, N.mulVec g = b := by
  have h1 := M.transpose.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at h1
  have h2 : Module.finrank (ZMod 2) (LinearMap.range M.transpose.mulVecLin) = M.rank := by
    rw [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose]
  have h3 : LinearMap.range N.mulVecLin ≤ LinearMap.ker M.transpose.mulVecLin := by
    rintro _ ⟨g, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h0,
      Matrix.zero_mulVec]
  have h4 : Module.finrank (ZMod 2) (LinearMap.range N.mulVecLin) = N.rank :=
    Matrix.finrank_range_mulVecLin N
  have h5 := Submodule.eq_of_le_of_finrank_eq h3 (by omega)
  have h6 : b ∈ LinearMap.ker M.transpose.mulVecLin := hb
  rw [← h5] at h6
  exact h6

end matrix

variable {V : Type*} {G : SimpleGraph V} (R : Rotation G)

/-- A sum over all darts is a sum over the edges, both directions of each edge taken together. -/
theorem sum_darts [Fintype G.Dart] [Fintype G.edgeSet] (o : G.edgeSet → G.Dart)
    (ho : ∀ e, (o e).edge = e) (t : G.Dart → ZMod 2) :
    ∑ d, t d = ∑ e, (t (o e) + t (o e).symm) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun d : G.Dart => (⟨d.edge, d.edge_mem⟩ : G.edgeSet)) t]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h : (Finset.univ.filter fun d : G.Dart => (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = e)
      = {o e, (o e).symm} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    rw [← dart_edge_eq_iff, ho, Subtype.ext_iff]
  rw [h, Finset.sum_pair (Dart.symm_ne _).symm]

theorem const_of_connected (hG : G.Connected) {K : Type*} (h : V → K)
    (hh : ∀ d : G.Dart, h d.fst = h d.snd) (x y : V) : h x = h y := by
  obtain ⟨p⟩ := hG.preconnected x y
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hh ⟨(_, _), hadj⟩).trans ih

theorem const_on_faces [Finite V] (hG : G.Connected) (hR : R.IsPlane) {K : Type*} (h : R.faces → K)
    (hh : ∀ d : G.Dart, h ⟨R.face d, d, rfl⟩ = h ⟨R.face d.symm, d.symm, rfl⟩) (x y : R.faces) :
    h x = h y := by
  have h1 := (Nat.card_eq_one_iff_unique.1 (dual_quot R hG hR)).1
  have h2 : ∀ f f', R.dualRel ∅ f f' → h f = h f' := by
    rintro ⟨f, hf⟩ ⟨f', hf'⟩ ⟨d, _, h1, h2⟩
    simp only at h1 h2
    subst h1 h2
    exact hh d
  exact congrArg (Quot.lift h h2) (h1.elim (Quot.mk _ x) (Quot.mk _ y))

theorem cut_of_even [Finite V] [Fintype G.Dart] (hG : G.Connected) (hR : R.IsPlane)
    (b : Sym2 V → ZMod 2)
    (hb : ∀ f : R.faces, ∑ d : G.Dart, (open Classical in if R.face d = f then b d.edge else 0) = 0) :
    ∃ g : V → ZMod 2, ∀ d : G.Dart, g d.fst + g d.snd = b d.edge := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite G.edgeSet
  have : Finite R.faces := Set.toFinite _
  have := Fintype.ofFinite R.faces
  have := hG.nonempty
  have hex : ∀ e : G.edgeSet, ∃ d : G.Dart, d.edge = e := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | mk x y => exact ⟨⟨(x, y), he⟩, rfl⟩
  choose o ho using hex
  have ho' : ∀ d : G.Dart, o ⟨d.edge, d.edge_mem⟩ = d ∨ o ⟨d.edge, d.edge_mem⟩ = d.symm := fun d =>
    (dart_edge_eq_iff _ _).1 (ho _)
  let F : G.Dart → R.faces := fun d => ⟨R.face d, d, rfl⟩
  have hFne : Nonempty R.faces := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h1 := dual_quot R hG hR
    obtain ⟨q⟩ := (Nat.card_eq_one_iff_unique.1 h1).2
    obtain ⟨f, _⟩ := Quot.exists_rep q
    exact hne.false f
  let N := inc (fun e => (o e).fst) (fun e => (o e).snd)
  let M := inc (fun e => F (o e)) (fun e => F (o e).symm)
  have hN : N.rank + 1 = Fintype.card V := by
    apply inc_rank
    intro h hh
    apply const_of_connected hG
    intro d
    have := hh ⟨d.edge, d.edge_mem⟩
    rcases ho' d with h1 | h1 <;> rw [h1] at this
    · exact this
    · exact this.symm
  have hM : M.rank + 1 = Fintype.card R.faces := by
    apply inc_rank
    intro h hh
    apply const_on_faces R hG hR
    intro d
    have := hh ⟨d.edge, d.edge_mem⟩
    rcases ho' d with h1 | h1 <;> rw [h1] at this
    · exact this
    · rw [Dart.symm_symm] at this
      exact this.symm
  have hr : N.rank + M.rank = Fintype.card G.edgeSet := by
    have h4 : Nat.card V + R.faces.ncard = G.edgeSet.ncard + 2 := hR
    rw [← Nat.card_eq_fintype_card] at hN hM ⊢
    have h5 : Nat.card R.faces = R.faces.ncard := rfl
    have h6 : Nat.card G.edgeSet = G.edgeSet.ncard := rfl
    omega
  have h0 : M.transpose * N = 0 := by
    ext f v
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have e1 : ∀ e, M.transpose f e * N e v =
        ((if F (o e) = f then 1 else 0) *
            ((if (o e).fst = v then 1 else 0) + (if (o e).snd = v then 1 else 0)) +
          (if F (o e).symm = f then 1 else 0) *
            ((if (o e).symm.fst = v then 1 else 0) + (if (o e).symm.snd = v then 1 else 0)) :
            ZMod 2) := by
      intro e
      rw [Matrix.transpose_apply]
      change ((if F (o e) = f then 1 else 0) + (if F (o e).symm = f then 1 else 0) : ZMod 2) *
        ((if (o e).fst = v then 1 else 0) + (if (o e).snd = v then 1 else 0)) = _
      rw [show (o e).symm.fst = (o e).snd from rfl, show (o e).symm.snd = (o e).fst from rfl]
      ring
    rw [Finset.sum_congr rfl fun e _ => e1 e,
      ← sum_darts o ho (fun d => (if F d = f then 1 else 0) *
            ((if d.fst = v then 1 else 0) + (if d.snd = v then 1 else 0)))]
    simp only [mul_add]
    rw [Finset.sum_add_distrib,
      ← Equiv.sum_comp (phi R) (fun d => (if F d = f then (1 : ZMod 2) else 0) *
            (if d.fst = v then 1 else 0))]
    have e2 : ∀ d, F (phi R d) = F d := fun d => Subtype.ext (face_along R d)
    have e3 : ∀ d, (phi R d).fst = d.snd := fst_along R
    simp only [e2, e3]
    exact CharTwo.add_self_eq_zero _
  obtain ⟨g, hg⟩ := exact_of_rank N M h0 hr (fun e => b e) (by
    ext f
    rw [Pi.zero_apply, ← hb f, sum_darts o ho]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    change ((if F (o e) = f then 1 else 0) + (if F (o e).symm = f then 1 else 0) : ZMod 2) * _ = _
    rw [Dart.edge_symm, ho]
    have e4 : ∀ d, (F d = f) = (R.face d = f) := fun d => propext Subtype.ext_iff
    simp only [e4, add_mul, ite_mul, one_mul, zero_mul])
  refine ⟨g, fun d => ?_⟩
  have h7 := congrFun hg ⟨d.edge, d.edge_mem⟩
  have h8 := inc_mulVec (fun e => (o e).fst) (fun e => (o e).snd) g ⟨d.edge, d.edge_mem⟩
  have h9 := h8.symm.trans h7
  rcases ho' d with h1 | h1 <;> rw [h1] at h9
  · exact h9
  · rw [add_comm]; exact h9

end PlaneGraph.CubicProof
