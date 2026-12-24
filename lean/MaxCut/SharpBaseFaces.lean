module

public import MaxCut.SharpBase

/-! # The examples: the `k + 2` faces of the ladder -/

@[expose] public section

namespace PlaneGraph.SharpProof
variable {k : ℕ}

/-- the half-edge that follows on the boundary of a face of the ladder -/
def ph (h : Fin (2 * k) × Fin 3) : Fin (2 * k) × Fin 3 := ((io h).1, (io h).2 + 1)

/-- the ends of the chord outside -/
def Sp (p : Fin (2 * k)) : Prop := p.1 = 0 ∨ p.1 = k

theorem sc_spec (p : Fin (2 * k)) :
    p.1 + 1 = 2 * k ∧ (sc p).1 = 0 ∨ p.1 + 1 < 2 * k ∧ (sc p).1 = p.1 + 1 := by
  have := p.2
  rw [sc_val]; split_ifs <;> omega
theorem pr_spec (p : Fin (2 * k)) :
    p.1 = 0 ∧ (pr p).1 = 2 * k - 1 ∨ 0 < p.1 ∧ (pr p).1 = p.1 - 1 := by
  rw [pr_val]; split_ifs <;> omega
theorem ch_spec (p : Fin (2 * k)) :
    p.1 = 0 ∧ (ch p).1 = k ∨ p.1 = k ∧ (ch p).1 = 0 ∨
      p.1 ≠ 0 ∧ p.1 ≠ k ∧ (ch p).1 = 2 * k - p.1 := by
  rw [ch_val]; split_ifs <;> omega

theorem su_s {p : Fin (2 * k)} (h : Sp p) : su p = 1 := ite_eq_left h
theorem su_r {p : Fin (2 * k)} (h : ¬ Sp p) : su p = 2 := ite_eq_right h
theorem cp_s {p : Fin (2 * k)} (h : Sp p) : cp p = 2 := ite_eq_left h
theorem cp_r {p : Fin (2 * k)} (h : ¬ Sp p) : cp p = 1 := ite_eq_right h

theorem ph_su_s {p : Fin (2 * k)} (h : Sp (sc p)) : ph (p, su p) = (sc p, su (sc p)) := by
  rw [ph, io_su, su_s h]; rfl
theorem ph_su_r {p : Fin (2 * k)} (h : ¬ Sp (sc p)) : ph (p, su p) = (sc p, cp (sc p)) := by
  rw [ph, io_su, cp_r h]; rfl
theorem sp_ch {p : Fin (2 * k)} : Sp (ch p) ↔ Sp p := by
  have := p.2
  have := ch_spec p
  unfold Sp; omega
theorem ph_cp_s {p : Fin (2 * k)} (h : Sp p) : ph (p, cp p) = (ch p, 0) := by
  rw [ph, io_cp, cp_s (sp_ch.2 h)]; rfl
theorem ph_cp_r {p : Fin (2 * k)} (h : ¬ Sp p) : ph (p, cp p) = (ch p, su (ch p)) := by
  have h' : ¬ Sp (ch p) := fun e => h (sp_ch.1 e)
  rw [ph, io_cp, cp_r h', su_r h']; rfl
theorem ph_pr_s {p : Fin (2 * k)} (h : Sp (pr p)) : ph (p, 0) = (pr p, cp (pr p)) := by
  rw [ph, io_zero, cp_s h, su_s h]; rfl
theorem ph_pr_r {p : Fin (2 * k)} (h : ¬ Sp (pr p)) : ph (p, 0) = (pr p, 0) := by
  rw [ph, io_zero, su_r h]; rfl

/-- the number of the face inside at the edge from `p` to `p + 1` -/
def re (p : Fin (2 * k)) : Fin k := ⟨if p.1 < k then p.1 else 2 * k - 1 - p.1, by split_ifs <;> omega⟩

theorem re_spec (p : Fin (2 * k)) :
    p.1 < k ∧ (re p).1 = p.1 ∨ k ≤ p.1 ∧ (re p).1 = 2 * k - 1 - p.1 := by
  unfold re; simp only; split_ifs <;> omega

instance (p : Fin (2 * k)) : Decidable (Sp p) := inferInstanceAs (Decidable (_ ∨ _))

/-- the face of a half-edge -/
def lab (h : Fin (2 * k) × Fin 3) : Fin k ⊕ Bool :=
  if h.2 = su h.1 then .inl (re h.1)
  else if h.2 = 0 then .inr (decide (1 ≤ h.1.1 ∧ h.1.1 ≤ k))
  else if Sp h.1 then .inr (decide (h.1.1 = 0)) else .inl (re (ch h.1))

theorem lab_su (p : Fin (2 * k)) : lab (p, su p) = .inl (re p) := by simp [lab]
theorem lab_pr (p : Fin (2 * k)) : lab (p, 0) = .inr (decide (1 ≤ p.1 ∧ p.1 ≤ k)) := by
  simp [lab, (su_ne p).symm]
theorem lab_cp_s {p : Fin (2 * k)} (h : Sp p) : lab (p, cp p) = .inr (decide (p.1 = 0)) := by
  simp [lab, cp_ne_su, cp_ne, h]
theorem lab_cp_r {p : Fin (2 * k)} (h : ¬ Sp p) : lab (p, cp p) = .inl (re (ch p)) := by
  simp [lab, cp_ne_su, cp_ne, h]

/-- a half-edge on every face -/
def rp (hk : 1 ≤ k) : Fin k ⊕ Bool → Fin (2 * k) × Fin 3
  | .inl i => (⟨i.1, by omega⟩, su (k := k) ⟨i.1, by omega⟩)
  | .inr true => (⟨0, by omega⟩, cp (k := k) ⟨0, by omega⟩)
  | .inr false => (⟨k, by omega⟩, cp (k := k) ⟨k, by omega⟩)

theorem lab_ph (h : Fin (2 * k) × Fin 3) : lab (ph h) = lab h := by
  obtain ⟨p, j⟩ := h
  have hp := p.2
  rcases cases_half p j with rfl | rfl | rfl
  · have h1 := pr_spec p
    by_cases h : Sp (pr p)
    · rw [ph_pr_s h, lab_cp_s h, lab_pr]
      unfold Sp at h
      congr 1
      rw [decide_eq_decide]
      omega
    · rw [ph_pr_r h, lab_pr, lab_pr]
      unfold Sp at h
      congr 1
      rw [decide_eq_decide]
      omega
  · have h1 := sc_spec p
    have h2 := re_spec p
    by_cases h : Sp (sc p)
    · rw [ph_su_s h, lab_su, lab_su]
      have h3 := re_spec (sc p)
      unfold Sp at h
      congr 1
      ext
      omega
    · rw [ph_su_r h, lab_cp_r h, lab_su]
      have h3 := re_spec (ch (sc p))
      have h4 := ch_spec (sc p)
      unfold Sp at h
      congr 1
      ext
      omega
  · have h1 := ch_spec p
    by_cases h : Sp p
    · rw [ph_cp_s h, lab_pr, lab_cp_s h]
      unfold Sp at h
      congr 1
      rw [decide_eq_decide]
      omega
    · rw [ph_cp_r h, lab_su, lab_cp_r h]

theorem lab_rp (hk : 1 ≤ k) (y : Fin k ⊕ Bool) : lab (rp hk y) = y := by
  rcases y with i | b
  · have := i.2
    rw [rp, lab_su]
    congr 1
    ext
    have := re_spec (⟨i.1, by omega⟩ : Fin (2 * k))
    simp only at this
    omega
  · cases b
    · rw [rp, lab_cp_s (p := ⟨k, by omega⟩) (Or.inr rfl)]
      congr 1
      exact decide_eq_false (by simp only; omega)
    · rw [rp, lab_cp_s (p := ⟨0, by omega⟩) (Or.inl rfl)]
      rfl

/-- `h'` follows after some steps -/
def Re {α : Type*} (f : α → α) (h h' : α) : Prop := ∃ n, f^[n] h = h'

theorem Re.refl {α : Type*} (f : α → α) (h : α) : Re f h h := ⟨0, rfl⟩
theorem Re.step {α : Type*} {f : α → α} {h h' : α} (H : Re f (f h) h') : Re f h h' :=
  let ⟨n, hn⟩ := H; ⟨n + 1, by rw [Function.iterate_succ_apply, hn]⟩
theorem Re.trans {α : Type*} {f : α → α} {a b c : α} (H : Re f a b) (H' : Re f b c) : Re f a c := by
  obtain ⟨n, rfl⟩ := H
  obtain ⟨m, rfl⟩ := H'
  exact ⟨m + n, by rw [Function.iterate_add_apply]⟩

theorem reach_su (hk : 1 ≤ k) (p : Fin (2 * k)) : Re ph (p, su p) (rp hk (.inl (re p))) := by
  have hp := p.2
  have key : ∀ q : Fin (2 * k), q.1 = (re p).1 → (q, su q) = rp hk (.inl (re p)) := by
    rintro ⟨q, hq⟩ h
    simp only at h
    subst h
    rfl
  have h1 := sc_spec p
  have h2 := re_spec p
  by_cases h : p.1 < k
  · rw [key p (by omega)]
    exact Re.refl _ _
  · apply Re.step
    by_cases h' : Sp (sc p)
    · rw [ph_su_s h', key]
      · exact Re.refl _ _
      · unfold Sp at h'; omega
    · rw [ph_su_r h']
      apply Re.step
      have h3 := ch_spec (sc p)
      rw [ph_cp_r h', key]
      · exact Re.refl _ _
      · unfold Sp at h'; omega

theorem reach_true (hk : 1 ≤ k) : ∀ n, ∀ p : Fin (2 * k), p.1 = n + 1 → p.1 ≤ k →
    Re ph (p, 0) (rp hk (.inr true)) := by
  intro n
  induction n with
  | zero =>
    intro p h _
    have h0 : pr p = ⟨0, by omega⟩ := by ext; rw [pr_val]; simp [h]
    apply Re.step
    rw [ph_pr_s (by rw [h0]; exact Or.inl rfl), h0]
    exact Re.refl _ _
  | succ n ih =>
    intro p h h'
    have h0 : (pr p).1 = n + 1 := by rw [pr_val]; simp [h]
    apply Re.step
    rw [ph_pr_r (by unfold Sp; omega)]
    exact ih _ h0 (by omega)

theorem reach_false (hk : 1 ≤ k) : ∀ n, ∀ p : Fin (2 * k), p.1 = k + n + 1 →
    Re ph (p, 0) (rp hk (.inr false)) := by
  intro n
  induction n with
  | zero =>
    intro p h
    have h0 : pr p = ⟨k, by omega⟩ := by ext; rw [pr_val]; simp [h]
    apply Re.step
    rw [ph_pr_s (by rw [h0]; exact Or.inr rfl), h0]
    exact Re.refl _ _
  | succ n ih =>
    intro p h
    have h0 : (pr p).1 = k + n + 1 := by rw [pr_val]; simp [h]; omega
    apply Re.step
    rw [ph_pr_r (by unfold Sp; omega)]
    exact ih _ h0

theorem reach_rp (hk : 1 ≤ k) (h : Fin (2 * k) × Fin 3) : Re ph h (rp hk (lab h)) := by
  obtain ⟨p, j⟩ := h
  have hp := p.2
  rcases cases_half p j with rfl | rfl | rfl
  · rw [lab_pr]
    by_cases h : 1 ≤ p.1 ∧ p.1 ≤ k
    · rw [decide_eq_true h]
      exact reach_true hk (p.1 - 1) p (by omega) h.2
    · rw [decide_eq_false h]
      by_cases h0 : p.1 = 0
      · have h1 : (pr p).1 = 2 * k - 1 := by rw [pr_val, ite_eq_left h0]
        apply Re.step
        by_cases h2 : k = 1
        · have h3 : pr p = ⟨k, by omega⟩ := by ext; rw [h1]; simp only; omega
          rw [ph_pr_s (by rw [h3]; exact Or.inr rfl), h3]
          exact Re.refl _ _
        · rw [ph_pr_r (by unfold Sp; omega)]
          exact reach_false hk (k - 2) _ (by omega)
      · exact reach_false hk (p.1 - k - 1) p (by omega)
  · rw [lab_su]
    exact reach_su hk p
  · by_cases h : Sp p
    · rw [lab_cp_s h]
      rcases h with h | h
      · have e : p = ⟨0, by omega⟩ := Fin.ext h
        rw [decide_eq_true h, rp, ← e]
        exact Re.refl _ _
      · have e : p = ⟨k, by omega⟩ := Fin.ext h
        rw [decide_eq_false (by omega), rp, ← e]
        exact Re.refl _ _
    · rw [lab_cp_r h]
      apply Re.step
      rw [ph_cp_r h]
      exact reach_su hk _

end PlaneGraph.SharpProof
