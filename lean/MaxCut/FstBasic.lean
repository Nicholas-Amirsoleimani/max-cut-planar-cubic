module

public import MaxCut.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

/-! # Joins as finite edge sets, their boundary modulo 2, and the path lemma -/

@[expose] public section

namespace PlaneGraph.FstProof
open Finset
open scoped symmDiff

variable {V : Type*} [DecidableEq V]

/-- The boundary of an edge set modulo 2. -/
def bd (F : Finset (Sym2 V)) (v : V) : ZMod 2 := ∑ e ∈ F, if v ∈ e then 1 else 0

/-- The indicator of one vertex. -/
def dl (x v : V) : ZMod 2 := if v = x then 1 else 0

/-- `F` consists of edges of `H` and has the boundary `t`. -/
structure IsJ (H : SimpleGraph V) (t : V → ZMod 2) (F : Finset (Sym2 V)) : Prop where
  sub : ∀ e ∈ F, e ∈ H.edgeSet
  bd : bd F = t

theorem bd_symmDiff (F G : Finset (Sym2 V)) : bd (F ∆ G) = bd F + bd G := by
  funext v
  simp only [bd, Pi.add_apply]
  set g : Sym2 V → ZMod 2 := fun e => if v ∈ e then 1 else 0 with hg
  have h1 : ∑ e ∈ F ∆ G, g e = ∑ e ∈ F \ G, g e + ∑ e ∈ G \ F, g e := by
    rw [Finset.symmDiff_def, sum_union]
    exact disjoint_sdiff_sdiff
  have h2 : ∑ e ∈ F, g e = ∑ e ∈ F ∩ G, g e + ∑ e ∈ F \ G, g e := (sum_inter_add_sum_sdiff F G g).symm
  have h3 : ∑ e ∈ G, g e = ∑ e ∈ F ∩ G, g e + ∑ e ∈ G \ F, g e := by
    rw [inter_comm]; exact (sum_inter_add_sum_sdiff G F g).symm
  rw [h1, h2, h3]
  generalize ∑ e ∈ F ∩ G, g e = a
  generalize ∑ e ∈ F \ G, g e = b
  generalize ∑ e ∈ G \ F, g e = c
  revert a b c; decide

theorem bd_edge {a b : V} (h : a ≠ b) : bd {s(a, b)} = dl a + dl b := by
  funext v
  simp only [bd, sum_singleton, Pi.add_apply, dl, Sym2.mem_iff]
  by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all

variable {H : SimpleGraph V}

theorem IsJ.symmDiff {s t : V → ZMod 2} {F G : Finset (Sym2 V)} (hF : IsJ H s F) (hG : IsJ H t G) :
    IsJ H (s + t) (F ∆ G) := by
  refine ⟨fun e he => ?_, by rw [bd_symmDiff, hF.bd, hG.bd]⟩
  rcases Finset.mem_symmDiff.1 he with h | h
  · exact hF.sub e h.1
  · exact hG.sub e h.1

theorem IsJ.edge {a b : V} (h : H.Adj a b) : IsJ H (dl a + dl b) {s(a, b)} :=
  ⟨fun e he => by rw [mem_singleton] at he; rw [he]; exact h, bd_edge h.ne⟩

theorem IsJ.congr {s t : V → ZMod 2} {F : Finset (Sym2 V)} (hF : IsJ H s F) (h : s = t) : IsJ H t F :=
  h ▸ hF

theorem card_symmDiff_le (F G : Finset (Sym2 V)) : (F ∆ G).card ≤ F.card + G.card := by
  rw [Finset.symmDiff_def]
  refine (card_union_le _ _).trans (add_le_add (card_le_card sdiff_subset) (card_le_card sdiff_subset))

theorem card_symmDiff (F G : Finset (Sym2 V)) : (F ∆ G).card = (F \ G).card + (G \ F).card := by
  rw [Finset.symmDiff_def, card_union_of_disjoint]
  exact disjoint_sdiff_sdiff

/-- Exchanging a part of the difference of two sets keeps the sum of the sizes. -/
theorem card_exchange {F M J : Finset (Sym2 V)} (h : J ⊆ F ∆ M) :
    (F ∆ J).card + (M ∆ J).card = F.card + M.card := by
  have h1 : J \ F = J ∩ M := by
    ext e; have := @h e; simp only [Finset.mem_symmDiff, mem_sdiff, mem_inter] at *; tauto
  have h2 : J \ M = J ∩ F := by
    ext e; have := @h e; simp only [Finset.mem_symmDiff, mem_sdiff, mem_inter] at *; tauto
  have h3 := card_inter_add_card_sdiff F J
  have h4 := card_inter_add_card_sdiff M J
  rw [card_symmDiff, card_symmDiff, h1, h2, inter_comm J M, inter_comm J F]
  omega

theorem card_agree {M M' J : Finset (Sym2 V)} (h : ∀ e ∈ J, e ∈ M ↔ e ∈ M') :
    (M' ∆ J).card + M.card = (M ∆ J).card + M'.card := by
  have h1 : J \ M = J \ M' := by
    ext e; have := h e; simp only [mem_sdiff] at *; tauto
  have h2 : M ∩ J = M' ∩ J := by
    ext e; have := h e; simp only [mem_inter] at *; tauto
  have h3 := card_inter_add_card_sdiff M J
  have h4 := card_inter_add_card_sdiff M' J
  rw [card_symmDiff, card_symmDiff, h1]
  rw [h2] at h3
  omega

/-- The path lemma: a join with a vertex `p` of odd degree contains the edges of a path from `p` to
another vertex of odd degree, or to the first vertex on it that lies in `D`. -/
theorem walk (D : Set V) (n : ℕ) : ∀ (J : Finset (Sym2 V)), J.card = n → ∀ t, IsJ H t J →
    ∀ p, p ∉ D → t p ≠ 0 → ∃ J1 ⊆ J, ∃ q, q ≠ p ∧ IsJ H (dl p + dl q) J1 ∧
      ((q ∉ D ∧ t q ≠ 0 ∧ ∀ e ∈ J1, ∀ v ∈ e, v ∉ D) ∨
       (q ∈ D ∧ ∃ a, a ∉ D ∧ s(a, q) ∈ J1 ∧ ∀ e ∈ J1, (∃ v ∈ e, v ∈ D) → e = s(a, q))) := by
  induction n with
  | zero =>
    intro J hJ t ht p _ hp
    rw [card_eq_zero] at hJ
    subst hJ
    exact absurd (by rw [← ht.bd]; simp [bd]) hp
  | succ n ih =>
    intro J hJ t ht p hpD hp
    have hex : ∃ e ∈ J, p ∈ e := by
      by_contra hcon
      push Not at hcon
      apply hp
      rw [← ht.bd]
      exact sum_eq_zero fun e he => by simp [hcon e he]
    obtain ⟨e, heJ, hpe⟩ := hex
    obtain ⟨r, rfl⟩ := Sym2.mem_iff_exists.1 hpe
    have hadj : H.Adj p r := ht.sub _ heJ
    have hne : r ≠ p := hadj.ne'
    have hone := IsJ.edge hadj
    by_cases hrD : r ∈ D
    · refine ⟨{s(p, r)}, by simpa using heJ, r, hne, hone, Or.inr ⟨hrD, p, hpD, by simp, ?_⟩⟩
      intro e he _
      simpa using he
    by_cases hr : t r = 0
    · have hE : J ∆ {s(p, r)} = J.erase s(p, r) := by
        ext e
        simp only [Finset.mem_symmDiff, mem_singleton, mem_erase]
        constructor
        · rintro (h | ⟨rfl, h⟩)
          · tauto
          · exact absurd heJ h
        · tauto
      have hJ' := ht.symmDiff hone
      rw [hE] at hJ'
      have hc : (J.erase s(p, r)).card = n := by rw [card_erase_of_mem heJ, hJ]; rfl
      have htr : (t + (dl p + dl r)) r ≠ 0 := by simp [hr, dl, hne]
      obtain ⟨J1, hJ1, q, hqr, hq, hcase⟩ := ih _ hc _ hJ' r hrD htr
      have hqp : q ≠ p := by
        rintro rfl
        rcases hcase with ⟨_, h, _⟩ | ⟨h, _⟩
        · apply h
          have : t q = 1 := by
            revert hp; generalize t q = a; revert a; decide
          simp only [Pi.add_apply, this, dl, hne.symm]
          decide
        · exact hpD h
      have hnot : s(p, r) ∉ J1 := fun h => by simpa using hJ1 h
      have hI : J1 ∆ {s(p, r)} = insert s(p, r) J1 := by
        ext e
        simp only [Finset.mem_symmDiff, mem_singleton, mem_insert]
        constructor
        · tauto
        · rintro (rfl | h)
          · exact Or.inr ⟨rfl, hnot⟩
          · exact Or.inl ⟨h, fun h' => hnot (h' ▸ h)⟩
      have hj := hq.symmDiff hone
      rw [hI] at hj
      refine ⟨insert s(p, r) J1, ?_, q, hqp, hj.congr ?_, ?_⟩
      · intro e he
        rcases mem_insert.1 he with rfl | he
        · exact heJ
        · exact mem_of_mem_erase (hJ1 he)
      · funext v
        simp only [Pi.add_apply]
        generalize dl r v = a
        generalize dl q v = b
        generalize dl p v = c
        revert a b c; decide
      · rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, a, ha, h2, h3⟩
        · refine Or.inl ⟨h1, ?_, ?_⟩
          · simpa [dl, hqp, hqr] using h2
          · intro e he v hv
            rcases mem_insert.1 he with rfl | he
            · rcases Sym2.mem_iff.1 hv with rfl | rfl
              · exact hpD
              · exact hrD
            · exact h3 e he v hv
        · refine Or.inr ⟨h1, a, ha, mem_insert_of_mem h2, ?_⟩
          rintro e he ⟨v, hv, hvD⟩
          rcases mem_insert.1 he with rfl | he
          · rcases Sym2.mem_iff.1 hv with rfl | rfl
            · exact absurd hvD hpD
            · exact absurd hvD hrD
          · exact h3 e he ⟨v, hv, hvD⟩
    · refine ⟨{s(p, r)}, by simpa using heJ, r, hne, hone, Or.inl ⟨hrD, hr, ?_⟩⟩
      intro e he v hv
      rw [mem_singleton] at he
      subst he
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact hpD
      · exact hrD

/-- Two connected vertices are joined by an edge set. -/
theorem exists_path {x y : V} (h : H.Reachable x y) : ∃ J, IsJ H (dl x + dl y) J := by
  obtain ⟨p⟩ := h
  induction p with
  | nil =>
    refine ⟨∅, by simp, ?_⟩
    funext v
    simp only [bd, sum_empty, Pi.add_apply]
    generalize dl _ v = a
    revert a; decide
  | cons hadj p ih =>
    obtain ⟨J, hJ⟩ := ih
    refine ⟨_, (IsJ.edge hadj).symmDiff hJ |>.congr ?_⟩
    funext v
    simp only [Pi.add_apply]
    generalize dl _ v = a
    generalize dl _ v = b
    generalize dl _ v = c
    revert a b c; decide

theorem exists_join (hH : H.Connected) (x0 : V) (T : Finset V) :
    ∃ J, IsJ H ((fun v => if v ∈ T then 1 else 0) + fun v => (T.card : ZMod 2) * dl x0 v) J := by
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by funext v; simp [bd]⟩
  | insert a T ha ih =>
    obtain ⟨J, hJ⟩ := ih
    obtain ⟨K, hK⟩ := exists_path (hH.preconnected a x0)
    refine ⟨_, (hJ.symmDiff hK).congr ?_⟩
    funext v
    simp only [Pi.add_apply, card_insert_of_notMem ha, mem_insert, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul]
    have : (if v = a ∨ v ∈ T then (1 : ZMod 2) else 0) = (if v ∈ T then 1 else 0) + dl a v := by
      unfold dl
      by_cases h1 : v = a <;> by_cases h2 : v ∈ T <;> simp_all
    rw [this]
    ring

end PlaneGraph.FstProof
