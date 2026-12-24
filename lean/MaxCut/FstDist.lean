module

public import MaxCut.FstBasic

/-! # Sizes of smallest joins as a height function; the edges of a smallest join that leave a
component of a level set (after Sebő) -/

@[expose] public section

namespace PlaneGraph.FstProof
open Finset
open scoped symmDiff

variable {V : Type*} [DecidableEq V]

/-- `f x` is the size of a smallest join with boundary `U + dl x`. -/
structure IsDist (H : SimpleGraph V) (U : V → ZMod 2) (f : V → ℕ) : Prop where
  le : ∀ x F, IsJ H (U + dl x) F → f x ≤ F.card
  ex : ∀ x, ∃ F, IsJ H (U + dl x) F ∧ F.card = f x

/-- The edges of `H` whose heights have a sum less than `s`. -/
def lev (H : SimpleGraph V) (f : V → ℕ) (s : ℕ) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ f x + f y < s
  symm := ⟨fun x y h => ⟨h.1.symm, by have := h.2; omega⟩⟩
  loopless := ⟨fun x h => H.loopless.irrefl x h.1⟩

variable {H : SimpleGraph V} {U : V → ZMod 2} {f : V → ℕ}

theorem IsDist.lip (hd : IsDist H U f) {x y : V} (h : H.Adj x y) : f x ≤ f y + 1 := by
  obtain ⟨F, hF, hc⟩ := hd.ex y
  have h1 := hd.le x _ ((hF.symmDiff (IsJ.edge h)).congr (by
    funext v
    simp only [Pi.add_apply]
    generalize dl x v = a
    generalize dl y v = b
    generalize U v = c
    revert a b c; decide))
  have h2 := card_symmDiff_le F {s(x, y)}
  rw [card_singleton] at h2
  omega

theorem IsDist.bound (hd : IsDist H U f) {s : ℕ} {y w : V} (h : (lev H f s).Reachable y w)
    (hw : 2 * f w ≤ s) : 2 * f y ≤ s := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => exact hw
  | cons hadj p =>
    have h1 := hd.lip hadj.1
    have h2 := hadj.2
    omega

/-- The exchange argument: a smallest join for a vertex `x` in the component of `u` does not contain
an edge at `u` that is too high. -/
theorem IsDist.noEdge (hd : IsDist H U f) {s : ℕ} {u v : V} (huv : H.Adj u v) (hs : s ≤ f u + f v)
    (hu : 2 * f u ≤ s) {x : V} (hx : (lev H f s).Reachable x u) :
    ∀ B, IsJ H (U + dl x + (dl u + dl v)) B → f x ≤ B.card := by
  obtain ⟨p⟩ := hx
  induction p with
  | nil =>
    intro B hB
    have := hd.le v B (hB.congr (by
      funext z
      simp only [Pi.add_apply]
      generalize dl _ z = a
      generalize dl _ z = b
      generalize U z = c
      revert a b c; decide))
    omega
  | @cons x x' u hadj p ih =>
    intro B hB
    have ih := ih huv hs hu
    have hxu : (lev H f s).Reachable x u := ⟨SimpleGraph.Walk.cons hadj p⟩
    have hbx := hd.bound hxu hu
    have hlt := hadj.2
    have hxx' : H.Adj x x' := hadj.1
    by_cases h1 : x = u
    · subst h1
      have := hd.le v B (hB.congr (by
        funext z
        simp only [Pi.add_apply]
        generalize dl _ z = a
        generalize dl _ z = b
        generalize U z = c
        revert a b c; decide))
      omega
    by_cases h2 : x = v
    · subst h2
      have := hd.le u B (hB.congr (by
        funext z
        simp only [Pi.add_apply]
        generalize dl _ z = a
        generalize dl _ z = b
        generalize U z = c
        revert a b c; decide))
      omega
    obtain ⟨C, hC, hCc⟩ := hd.ex x'
    have hBC := hB.symmDiff hC
    obtain ⟨J, hJ, q, hq, hJq, hcase⟩ := walk (H := H) (∅ : Set V) _ _ rfl _ hBC x (by simp) (by
      simp only [Pi.add_apply, dl, h1, h2, hxx'.ne, ite_true, ite_false]
      generalize U x = a
      revert a; decide)
    have hJ' : J ⊆ C ∆ B := by rwa [symmDiff_comm]
    have hex := card_exchange hJ
    have hj1 := hB.symmDiff hJq
    have hj2 := hC.symmDiff hJq
    have hqq : q = x' ∨ q = u ∨ q = v := by
      rcases hcase with ⟨_, h, _⟩ | ⟨h, _⟩
      · by_contra hcon
        push Not at hcon
        apply h
        simp only [Pi.add_apply, dl, hq, hcon.1, hcon.2.1, hcon.2.2, ite_false]
        generalize U q = a
        revert a; decide
      · exact absurd h (by simp)
    rcases hqq with rfl | rfl | rfl
    · have h3 := ih _ (hj1.congr (by
        funext z
        simp only [Pi.add_apply]
        generalize dl _ z = a
        generalize dl _ z = b
        generalize dl _ z = c
        generalize dl _ z = d
        generalize U z = e
        revert a b c d e; decide))
      have h4 := hd.le x _ (hj2.congr (by
        funext z
        simp only [Pi.add_apply]
        generalize dl _ z = a
        generalize dl _ z = b
        generalize U z = c
        revert a b c; decide))
      omega
    · have h3 := hd.le v _ (hj1.congr (by
        funext z
        simp only [Pi.add_apply]
        generalize dl x z = a
        generalize dl q z = b
        generalize dl v z = c
        generalize U z = e
        revert a b c e; decide))
      have h4 := hd.le q _ ((hj2.symmDiff (IsJ.edge hxx')).congr (by
        funext z
        simp only [Pi.add_apply]
        generalize dl x z = a
        generalize dl q z = b
        generalize dl x' z = c
        generalize U z = e
        revert a b c e; decide))
      have h5 := card_symmDiff_le (C ∆ J) {s(x, x')}
      rw [card_singleton] at h5
      omega
    · have h3 := hd.le u _ (hj1.congr (by
        funext z
        simp only [Pi.add_apply]
        generalize dl x z = a
        generalize dl q z = b
        generalize dl u z = c
        generalize U z = e
        revert a b c e; decide))
      have h4 := hd.le q _ ((hj2.symmDiff (IsJ.edge hxx')).congr (by
        funext z
        simp only [Pi.add_apply]
        generalize dl x z = a
        generalize dl q z = b
        generalize dl x' z = c
        generalize U z = e
        revert a b c e; decide))
      have h5 := card_symmDiff_le (C ∆ J) {s(x, x')}
      rw [card_singleton] at h5
      omega

theorem IsDist.notMem (hd : IsDist H U f) {s : ℕ} {u v : V} (huv : H.Adj u v) (hs : s ≤ f u + f v)
    (hu : 2 * f u ≤ s) {x : V} (hx : (lev H f s).Reachable x u) {F : Finset (Sym2 V)}
    (hF : IsJ H (U + dl x) F) (hc : F.card = f x) : s(u, v) ∉ F := by
  intro hmem
  have h1 := hd.noEdge huv hs hu hx _ (hF.symmDiff (IsJ.edge huv))
  have hE : F ∆ {s(u, v)} = F.erase s(u, v) := by
    ext e
    simp only [Finset.mem_symmDiff, mem_singleton, mem_erase]
    constructor
    · rintro (h | ⟨rfl, h⟩)
      · tauto
      · exact absurd hmem h
    · tauto
  rw [hE, card_erase_of_mem hmem] at h1
  have := card_pos.2 ⟨_, hmem⟩
  omega

/-- An edge that leaves a component of `lev H f s` is high. -/
theorem high_of_cross {s : ℕ} {u v w : V} (huv : H.Adj u v) (hu : (lev H f s).Reachable u w)
    (hv : ¬ (lev H f s).Reachable v w) : s ≤ f u + f v := by
  by_contra hcon
  exact hv ((SimpleGraph.Adj.reachable (G := lev H f s) ⟨huv.symm, by omega⟩).trans hu)

/-- Smallest joins for two vertices of a component can be chosen so that they differ only inside. -/
theorem IsDist.change (hd : IsDist H U f) {s : ℕ} {w b : V} (hw : 2 * f w ≤ s)
    (hb : (lev H f s).Reachable b w) {M : Finset (Sym2 V)} (hM : IsJ H (U + dl w) M)
    (hMc : M.card = f w) :
    ∃ M', IsJ H (U + dl b) M' ∧ M'.card = f b ∧
      ∀ e, (∃ v ∈ e, ¬ (lev H f s).Reachable v w) → (e ∈ M ↔ e ∈ M') := by
  by_cases hbw : b = w
  · subst hbw; exact ⟨M, hM, hMc, fun _ _ => Iff.rfl⟩
  obtain ⟨N, hN, hNc⟩ := hd.ex b
  have hbs := hd.bound hb hw
  obtain ⟨J, hJ, q, hq, hJq, hcase⟩ := walk (H := H) {v | ¬ (lev H f s).Reachable v w} _ _ rfl _
    (hM.symmDiff hN) w (by simp) (by
      simp only [Pi.add_apply, dl, Ne.symm hbw, ite_true, ite_false]
      generalize U w = a
      revert a; decide)
  rcases hcase with ⟨_, h, hin⟩ | ⟨hqD, a, ha, haq, _⟩
  · have hqb : q = b := by
      by_contra hcon
      apply h
      simp only [Pi.add_apply, dl, hq, hcon, ite_false]
      generalize U q = a
      revert a; decide
    subst hqb
    have hJ' : J ⊆ N ∆ M := by rwa [symmDiff_comm]
    have hex := card_exchange hJ
    have hj1 : IsJ H (U + dl q) (M ∆ J) := (hM.symmDiff hJq).congr (by
      funext z
      simp only [Pi.add_apply]
      generalize dl _ z = a
      generalize dl _ z = b
      generalize U z = c
      revert a b c; decide)
    have hj2 : IsJ H (U + dl w) (N ∆ J) := (hN.symmDiff hJq).congr (by
      funext z
      simp only [Pi.add_apply]
      generalize dl _ z = a
      generalize dl _ z = b
      generalize U z = c
      revert a b c; decide)
    have h1 := hd.le _ _ hj1
    have h2 := hd.le _ _ hj2
    refine ⟨M ∆ J, hj1, by omega, ?_⟩
    rintro e ⟨v, hv, hvD⟩
    have : e ∉ J := fun he => hin e he v hv hvD
    simp only [Finset.mem_symmDiff]
    tauto
  · exfalso
    have ha' : (lev H f s).Reachable a w := by simpa using ha
    have hqD' : ¬ (lev H f s).Reachable q w := hqD
    have hadj : H.Adj a q := hJq.sub _ haq
    have hhigh := high_of_cross hadj ha' hqD'
    have has := hd.bound ha' hw
    rcases Finset.mem_symmDiff.1 (hJ haq) with h | h
    · exact hd.notMem hadj hhigh has ha'.symm hM hMc h.1
    · exact hd.notMem hadj hhigh has (hb.trans ha'.symm) hN hNc h.1

/-- At most one edge of a smallest join is high and touches a given component, and it leaves it. -/
theorem IsDist.atMostOne (hd : IsDist H U f) {s : ℕ} {w x0 : V} (hw : 2 * f w ≤ s)
    {F : Finset (Sym2 V)} (hF : IsJ H (U + dl x0) F) (hFc : F.card = f x0) :
    ∃ e0 : Sym2 V, ∀ u v, (lev H f s).Reachable u w → s ≤ f u + f v → s(u, v) ∈ F →
      s(u, v) = e0 ∧ ¬ (lev H f s).Reachable v w := by
  by_cases hx0 : (lev H f s).Reachable x0 w
  · refine ⟨s(w, w), fun u v hu hs hmem => ?_⟩
    exact absurd hmem (hd.notMem (hF.sub _ hmem) hs (hd.bound hu hw) (hx0.trans hu.symm) hF hFc)
  obtain ⟨M, hM, hMc⟩ := hd.ex w
  have hwx : x0 ≠ w := by rintro rfl; exact hx0 (SimpleGraph.Reachable.refl _)
  obtain ⟨J, hJ, q, hq, hJq, hcase⟩ := walk (H := H) {v | (lev H f s).Reachable v w} _ _ rfl _
    (hF.symmDiff hM) x0 hx0 (by
      simp only [Pi.add_apply, dl, hwx, ite_true, ite_false]
      generalize U x0 = a
      revert a; decide)
  rcases hcase with ⟨hqD, h, _⟩ | ⟨hqD, a, ha, haq, hone⟩
  · exfalso
    apply h
    have hqw : q ≠ w := by rintro rfl; exact hqD (SimpleGraph.Reachable.refl _)
    simp only [Pi.add_apply, dl, hq, hqw, ite_false]
    generalize U q = a
    revert a; decide
  have hqD' : (lev H f s).Reachable q w := hqD
  have ha' : ¬ (lev H f s).Reachable a w := ha
  obtain ⟨M', hM', hMc', hag⟩ := hd.change hw hqD' hM hMc
  have hag' : ∀ e ∈ J, e ∈ M ↔ e ∈ M' := by
    intro e he
    apply hag
    by_cases h : ∃ v ∈ e, v ∈ {v | (lev H f s).Reachable v w}
    · exact ⟨a, by rw [hone e he h]; exact Sym2.mem_mk_left _ _, ha'⟩
    · push Not at h
      induction e with
      | _ y z => exact ⟨y, Sym2.mem_mk_left _ _, h y (Sym2.mem_mk_left _ _)⟩
  have h1 := card_agree hag'
  have h2 := card_exchange hJ
  have h3 := hd.le x0 _ ((hM'.symmDiff hJq).congr (by
    funext z
    simp only [Pi.add_apply]
    generalize dl _ z = a
    generalize dl _ z = b
    generalize U z = c
    revert a b c; decide))
  have hj : IsJ H (U + dl q) (F ∆ J) := (hF.symmDiff hJq).congr (by
    funext z
    simp only [Pi.add_apply]
    generalize dl _ z = a
    generalize dl _ z = b
    generalize U z = c
    revert a b c; decide)
  have h4 := hd.le q _ hj
  refine ⟨s(a, q), fun u v hu hs hmem => ?_⟩
  have h5 := hd.notMem (hF.sub _ hmem) hs (hd.bound hu hw) (hqD'.trans hu.symm) hj (by omega)
  have h6 : s(u, v) ∈ J := by
    by_contra hcon
    exact h5 (Finset.mem_symmDiff.2 (Or.inl ⟨hmem, hcon⟩))
  have h7 := hone _ h6 ⟨u, Sym2.mem_mk_left _ _, hu⟩
  refine ⟨h7, ?_⟩
  rcases Sym2.eq_iff.1 h7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd hu ha'
  · exact ha'

end PlaneGraph.FstProof
