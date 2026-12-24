module

public import MaxCut.SharpGraph

/-! # The examples: Euler's formula -/

@[expose] public section

namespace PlaneGraph.SharpProof
variable {k : ℕ}

theorem phi_em (p : Fin (2 * k)) {z : Fin 19 × Fin 3} (h : In z) :
    (M k).phi (em p z) = em p (step z) := by
  rw [CMap.phi, M_σ, sg_em p h]; rfl

theorem phi_ou (y : Fin (2 * k) × Fin 3) : (M k).phi (ou y) = em (io y).1 (pv (io y).2, 1) := by
  rw [CMap.phi, M_σ, sg_ou]; rfl

theorem phi_iterate (p : Fin (2 * k)) (n : ℕ) : ∀ z : Fin 19 × Fin 3,
    (∀ m, m < n → In (step^[m] z)) → (M k).phi^[n] (em p z) = em p (step^[n] z) := by
  induction n with
  | zero => intro z _; rfl
  | succ n ih =>
    intro z h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, phi_em p (show In z from h 0 (by omega)), ih]
    intro m hm
    have := h (m + 1) (by omega)
    rwa [Function.iterate_succ_apply] at this

theorem reach_ph (y : Fin (2 * k) × Fin 3) : Re (M k).phi (ou y) (ou (ph y)) := by
  apply Re.step
  rw [phi_ou]
  have h := reach_out (io y).2
  exact ⟨3, by rw [phi_iterate _ _ _ h.2, h.1]; rfl⟩

theorem reach_ladder {y y' : Fin (2 * k) × Fin 3} (h : Re ph y y') : Re (M k).phi (ou y) (ou y') := by
  obtain ⟨n, hn⟩ := h
  induction n generalizing y with
  | zero => obtain rfl : y = y' := hn; exact Re.refl _ _
  | succ n ih => exact (reach_ph y).trans (ih hn)

/-- the face of a half-edge -/
def Lab (h : Vx k × Fin 3) : (Fin (2 * k) × Fin 9) ⊕ (Fin k ⊕ Bool) :=
  if e : (fc (h.1.2, h.2)).1 < 9 then .inl (h.1.1, ⟨_, e⟩)
  else .inr (lab (h.1.1, ⟨(fc (h.1.2, h.2)).1 - 9, by omega⟩))

theorem Lab_in (p : Fin (2 * k)) (z : Fin 19 × Fin 3) (e : (fc z).1 < 9) :
    Lab (em p z) = .inl (p, ⟨_, e⟩) := dite_eq_left e
theorem Lab_out (p : Fin (2 * k)) (z : Fin 19 × Fin 3) (j : Fin 3) (e : (fc z).1 = 9 + j.1) :
    Lab (em p z) = .inr (lab (p, j)) := by
  have h : ¬ (fc z).1 < 9 := by omega
  have h' : Lab (em p z) = .inr (lab (p, ⟨(fc z).1 - 9, by omega⟩)) := dite_eq_right h
  rw [h']
  congr 3
  ext; simp only; omega

theorem Lab_ou (y : Fin (2 * k) × Fin 3) : Lab (ou y) = .inr (lab y) := Lab_out _ _ _ (fc_out y.2)

/-- a half-edge on every face -/
def Rp (hk : 1 ≤ k) : (Fin (2 * k) × Fin 9) ⊕ (Fin k ⊕ Bool) → Vx k × Fin 3
  | .inl y => em y.1 (frep ⟨y.2.1, by omega⟩)
  | .inr y => ou (rp hk y)

theorem faces_card (hk : 1 ≤ k) : (M k).rot.faces.ncard = 19 * k + 2 := by
  rw [(M k).faces_ncard Lab (Rp hk)]
  · simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  · intro h
    rcases half_cases h with ⟨p, z, hz, rfl⟩ | ⟨y, rfl⟩
    · rw [phi_em p hz]
      have e := fc_step z hz
      change Lab (em p (step z)) = _
      unfold Lab
      simp only [em, Prod.mk.eta, e]
    · rw [phi_ou, Lab_out _ _ _ (fc_enter (io y).2), Lab_ou, ← lab_ph y]; rfl
  · rintro (⟨p, f⟩ | y)
    · have e := fc_frep ⟨f.1, by omega⟩
      have e' := congrArg Fin.val e
      simp only at e'
      rw [Rp, Lab_in _ _ (by simp only; omega)]
      congr 2
      exact Fin.ext e'
    · rw [Rp, Lab_ou, lab_rp]
  · intro h
    obtain ⟨p, z, rfl⟩ : ∃ p z, h = em p z := ⟨h.1.1, (h.1.2, h.2), rfl⟩
    obtain ⟨n, -, hn, hin⟩ := reach_frep z
    have h1 : Re (M k).phi (em p z) (em p (frep (fc z))) := ⟨n, by rw [phi_iterate p n z hin, hn]⟩
    by_cases e : (fc z).1 < 9
    · rw [Lab_in p z e]
      exact h1
    · have e' : (fc z).1 = 9 + (⟨(fc z).1 - 9, by omega⟩ : Fin 3).1 := by simp only; omega
      rw [Lab_out p z _ e']
      rw [frep_out _ (by omega)] at h1
      exact h1.trans (reach_ladder (reach_rp hk (p, _)))

theorem isPlane (hk : 1 ≤ k) : (M k).rot.IsPlane := by
  have h := (M k).edges_ncard
  have hV : Nat.card (Vx k) = 38 * k := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]; omega
  rw [Rotation.IsPlane, faces_card hk]
  omega

end PlaneGraph.SharpProof
