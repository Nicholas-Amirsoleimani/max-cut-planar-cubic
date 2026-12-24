module

public import MaxCut.SharpMap
public import MaxCut.SharpBaseFaces
public import MaxCut.SharpTwo

/-! # The examples: every vertex of the ladder is replaced by a piece

The graph `G k` has the vertices `(p, x)`: the vertex `x` of the piece at the vertex `p` of the ladder. -/

@[expose] public section

namespace PlaneGraph.SharpProof
variable {k : ℕ}

/-- the vertices -/
abbrev Vx (k : ℕ) := Fin (2 * k) × Fin 19

/-- the half-edge `z` of the piece at `p` -/
def em (p : Fin (2 * k)) (z : Fin 19 × Fin 3) : Vx k × Fin 3 := ((p, z.1), z.2)

/-- the half-edge of a piece that belongs to a half-edge of the ladder -/
def ou (y : Fin (2 * k) × Fin 3) : Vx k × Fin 3 := em y.1 (pv y.2, 0)

/-- the number of a vertex with an edge that leads outside -/
def po (x : Fin 19) : Fin 3 := Fin.ofNat 3 x.1

/-- the involution of the half-edges -/
def sg (h : Vx k × Fin 3) : Vx k × Fin 3 :=
  if In (h.1.2, h.2) then em h.1.1 (T (h.1.2, h.2)) else ou (io (h.1.1, po h.1.2))

theorem po_pv : ∀ j, po (pv j) = j := by decide
theorem In_or : ∀ z, In z ∨ ∃ j, z = (pv j, 0) := by decide +kernel
theorem not_In : ∀ j, ¬ In (pv j, 0) := by decide

theorem half_cases (h : Vx k × Fin 3) : (∃ p z, In z ∧ h = em p z) ∨ ∃ y, h = ou y := by
  obtain ⟨⟨p, x⟩, i⟩ := h
  rcases In_or (x, i) with h | ⟨j, h⟩
  · exact Or.inl ⟨p, (x, i), h, rfl⟩
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact Or.inr ⟨(p, j), rfl⟩

theorem sg_em (p : Fin (2 * k)) {z : Fin 19 × Fin 3} (h : In z) : sg (em p z) = em p (T z) :=
  ite_eq_left h
theorem sg_ou (y : Fin (2 * k) × Fin 3) : sg (ou y) = ou (io y) := by
  have : sg (ou y) = ou (io (y.1, po (pv y.2))) := ite_eq_right (not_In y.2)
  rw [this, po_pv]

theorem em_inj {p q : Fin (2 * k)} {z w : Fin 19 × Fin 3} (h : em p z = em q w) : p = q ∧ z = w := by
  simp only [em, Prod.mk.injEq] at h
  exact ⟨h.1.1, Prod.ext h.1.2 h.2⟩

/-- the examples as cubic graphs with a cyclic order at every vertex -/
def M (k : ℕ) : CMap (Vx k) where
  σ := sg
  inv h := by
    rcases half_cases h with ⟨p, z, hz, rfl⟩ | ⟨y, rfl⟩
    · rw [sg_em p hz, sg_em p (T_in z hz), T_T z hz]
    · rw [sg_ou, sg_ou, io_io]
  inj := by
    rintro ⟨p, x⟩ i j h
    have key : ∀ i j, In (x, i) → ¬ In (x, j) → (sg ((p, x), i)).1 ≠ (sg ((p, x), j)).1 := by
      intro i j hi hj h
      rcases In_or (x, j) with h' | ⟨l, h'⟩
      · exact hj h'
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h'
        change (sg (em p (pv l, i))).1 = (sg (ou (p, l))).1 at h
        rw [sg_em p hi, sg_ou] at h
        exact io_loop (p, l) (congrArg Prod.fst h).symm
    by_cases hi : In (x, i) <;> by_cases hj : In (x, j)
    · apply T_inj x i j hi hj
      change (sg (em p (x, i))).1 = (sg (em p (x, j))).1 at h
      rw [sg_em p hi, sg_em p hj] at h
      exact congrArg Prod.snd h
    · exact absurd h (key i j hi hj)
    · exact absurd h.symm (key j i hj hi)
    · unfold In at hi hj
      push Not at hi hj
      exact hi.2.trans hj.2.symm
  loop h := by
    rcases half_cases h with ⟨p, z, hz, rfl⟩ | ⟨y, rfl⟩
    · rw [sg_em p hz]
      exact fun e => T_ne z hz (congrArg Prod.snd e)
    · rw [sg_ou]
      intro e
      have e' := congrArg Prod.fst e
      exact io_loop y e'

theorem M_σ (h : Vx k × Fin 3) : (M k).σ h = sg h := rfl

/-! ### Adjacency -/

theorem adj_of_Pa (p : Fin (2 * k)) {x y : Fin 19} (h : Pa x y) : (M k).graph.Adj (p, x) (p, y) := by
  obtain ⟨i, hi, rfl⟩ := h
  refine ⟨i, ?_⟩
  change (sg (em p (x, i))).1 = _
  rw [sg_em p hi]; rfl

theorem adj_out (y : Fin (2 * k) × Fin 3) :
    (M k).graph.Adj (y.1, pv y.2) ((io y).1, pv (io y).2) := by
  refine ⟨0, ?_⟩
  change (sg (ou y)).1 = _
  rw [sg_ou]; rfl

theorem adj_cases {v w : Vx k} (h : (M k).graph.Adj v w) :
    (v.1 = w.1 ∧ Pa v.2 w.2) ∨ ∃ y, v = (ou y).1 ∧ w = (ou (io y)).1 := by
  obtain ⟨p, x⟩ := v
  obtain ⟨i, rfl⟩ := h
  rcases In_or (x, i) with h | ⟨j, h⟩
  · left
    rw [M_σ, show ((p, x), i) = em p (x, i) from rfl, sg_em p h]
    exact ⟨rfl, i, h, rfl⟩
  · right
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    refine ⟨(p, j), rfl, ?_⟩
    rw [M_σ, show ((p, pv j), (0 : Fin 3)) = ou (p, j) from rfl, sg_ou]

theorem Pa_of_adj {v w : Vx k} (h : (M k).graph.Adj v w) (e : v.1 = w.1) : Pa v.2 w.2 := by
  rcases adj_cases h with h | ⟨y, rfl, rfl⟩
  · exact h.2
  · exact absurd e.symm (io_loop y)

theorem pv_inj : ∀ i j, pv i = pv j → i = j := by decide

theorem out_unique {u v w : Vx k} (h : (M k).graph.Adj u v) (h' : (M k).graph.Adj u w)
    (e : u.1 ≠ v.1) (e' : u.1 ≠ w.1) : v = w := by
  rcases adj_cases h with h | ⟨y, hy, rfl⟩
  · exact absurd h.1 e
  rcases adj_cases h' with h' | ⟨z, hz, rfl⟩
  · exact absurd h'.1 e'
  have : y = z := by
    have := hy.symm.trans hz
    have e1 := congrArg Prod.fst this
    have e2 := congrArg Prod.snd this
    exact Prod.ext e1 (pv_inj _ _ e2)
  rw [this]

theorem cliqueFree : (M k).graph.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 hs
  by_cases h1 : a.1 = b.1
  · by_cases h2 : a.1 = c.1
    · obtain ⟨i, hi, ei⟩ := Pa_of_adj hab h1
      obtain ⟨j, hj, ej⟩ := Pa_of_adj hac h2
      obtain ⟨l, hl, el⟩ := Pa_of_adj hbc (h1.symm.trans h2)
      refine T_tri a.2 i j l hi hj (by rw [ei]; exact hl) ?_
      rw [ei, ej, el]
    · have := out_unique hac.symm hbc.symm (Ne.symm h2) fun e => h2 (h1.trans e.symm)
      exact hab.ne this
  · by_cases h2 : a.1 = c.1
    · have := out_unique hab.symm hbc (Ne.symm h1) fun e => h1 (h2.trans e.symm)
      exact hac.ne this
    · exact hbc.ne (out_unique hab hac h1 h2)

/-! ### Two colors -/

theorem cut (B : SimpleGraph (Vx k)) (hB : B ≤ (M k).graph) (h : B.Colorable 2) :
    B.edgeSet.ncard ≤ 47 * k := by
  obtain ⟨C⟩ := h
  have h1 := (M k).sub_edges B hB C fun x y hxy => C.valid hxy
  have h2 : (∑ h : Vx k × Fin 3, if C h.1 = C ((M k).σ h).1 then 0 else 1) ≤
      ∑ _p : Fin (2 * k), 47 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro p _
    refine le_trans ?_ (cut_piece (α := Fin 2) (by decide) (fun x => C (p, x)))
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : In (x, i)
    · rw [ite_eq_left hi, M_σ, show ((p, x), i) = em p (x, i) from rfl, sg_em p hi]
      exact le_rfl
    · rw [ite_eq_right hi]
      split_ifs <;> decide
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega

end PlaneGraph.SharpProof
