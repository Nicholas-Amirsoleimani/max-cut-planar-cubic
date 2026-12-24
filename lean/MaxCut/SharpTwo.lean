module

public import MaxCut.SharpPiece

/-! # The examples: two colors on the piece -/

@[expose] public section

namespace PlaneGraph.SharpProof

theorem sum_expand (g : Fin 19 → Fin 19 → ℕ) :
    (∑ x : Fin 19, ∑ i : Fin 3, if In (x, i) then g x (T (x, i)).1 else 1) =
  (1 + g 0 3 + g 0 8) + (1 + g 1 5 + g 1 4) + (1 + g 2 7 + g 2 6) + (g 3 9 + g 3 0 + g 3 4) + (g 4
    10 + g 4 3 + g 4 1) + (g 5 6 + g 5 11 + g 5 1) + (g 6 12 + g 6 5 + g 6 2) + (g 7 13 + g 7 2 + g
    7 8) + (g 8 7 + g 8 0 + g 8 14) + (g 9 14 + g 9 3 + g 9 15) + (g 10 11 + g 10 15 + g 10 4) + (g
    11 16 + g 11 10 + g 11 5) + (g 12 16 + g 12 6 + g 12 13) + (g 13 17 + g 13 12 + g 13 7) + (g 14
    17 + g 14 8 + g 14 9) + (g 15 9 + g 15 10 + g 15 18) + (g 16 18 + g 16 11 + g 16 12) + (g 17 13
    + g 17 14 + g 17 18) + (g 18 17 + g 18 15 + g 18 16) := by
  rw [Fin.sum_univ_def, show List.finRange 19 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
    17, 18] from by decide +kernel]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.sum_univ_three]
  simp only [add_zero, add_assoc]
  rfl

/-- On a cycle of length five with two colors, some edge has two ends of the same color. -/
theorem five {α : Type*} [DecidableEq α] (h : ∀ a b c : α, a = b ∨ b = c ∨ a = c) (a b c d e : α) :
    (if a = b then 0 else 1) + (if b = c then 0 else 1) + (if c = d then 0 else 1) +
      (if d = e then 0 else 1) + (if e = a then 0 else 1) ≤ 4 := by
  by_contra hh
  have h1 : a ≠ b := by rintro rfl; apply hh; simp only [ite_true]; split_ifs <;> decide
  have h2 : b ≠ c := by rintro rfl; apply hh; simp only [ite_true]; split_ifs <;> decide
  have h3 : c ≠ d := by rintro rfl; apply hh; simp only [ite_true]; split_ifs <;> decide
  have h4 : d ≠ e := by rintro rfl; apply hh; simp only [ite_true]; split_ifs <;> decide
  have h5 : e ≠ a := by rintro rfl; apply hh; simp only [ite_true]; split_ifs <;> decide
  have h6 : a = c := by rcases h a b c with e | e | e; exacts [absurd e h1, absurd e h2, e]
  have h7 : c = e := by rcases h c d e with e | e | e; exacts [absurd e h3, absurd e h4, e]
  exact h5 (h7.symm.trans h6.symm)

theorem cut_piece {α : Type*} [DecidableEq α] (h : ∀ a b c : α, a = b ∨ b = c ∨ a = c)
    (c : Fin 19 → α) :
    (∑ x : Fin 19, ∑ i : Fin 3,
      if In (x, i) then (if c x = c (T (x, i)).1 then 0 else 1) else 1) ≤ 47 := by
  let g : Fin 19 → Fin 19 → ℕ := fun x y => if c x = c y then 0 else 1
  have hs : ∀ x y, g x y = g y x := by intro x y; simp only [g, eq_comm]
  have h1 : ∀ x y, g x y ≤ 1 := by intro x y; simp only [g]; split_ifs <;> decide
  have h5 : ∀ x y z u v, g x y + g y z + g z u + g u v + g v x ≤ 4 := by
    intro x y z u v
    exact five h (c x) (c y) (c z) (c u) (c v)
  have key := sum_expand g
  change (∑ x : Fin 19, ∑ i : Fin 3, if In (x, i) then g x (T (x, i)).1 else 1) ≤ 47
  rw [key]
  rw [hs 3 0]
  rw [hs 8 0]
  rw [hs 5 1]
  rw [hs 4 1]
  rw [hs 7 2]
  rw [hs 6 2]
  rw [hs 9 3]
  rw [hs 4 3]
  rw [hs 10 4]
  rw [hs 6 5]
  rw [hs 11 5]
  rw [hs 12 6]
  rw [hs 13 7]
  rw [hs 8 7]
  rw [hs 14 8]
  rw [hs 14 9]
  rw [hs 15 9]
  rw [hs 11 10]
  rw [hs 15 10]
  rw [hs 16 11]
  rw [hs 16 12]
  rw [hs 13 12]
  rw [hs 17 13]
  rw [hs 17 14]
  rw [hs 18 15]
  rw [hs 18 16]
  rw [hs 18 17]
  have p0 := h5 0 8 14 9 3
  rw [hs 14 9] at p0
  rw [hs 9 3] at p0
  rw [hs 3 0] at p0
  have p1 := h5 1 4 10 11 5
  rw [hs 11 5] at p1
  rw [hs 5 1] at p1
  have p2 := h5 2 6 12 13 7
  rw [hs 13 7] at p2
  rw [hs 7 2] at p2
  have p3 := h5 3 9 15 10 4
  rw [hs 15 10] at p3
  rw [hs 10 4] at p3
  rw [hs 4 3] at p3
  have p4 := h5 5 11 16 12 6
  rw [hs 16 12] at p4
  rw [hs 12 6] at p4
  rw [hs 6 5] at p4
  have p5 := h5 7 13 17 14 8
  rw [hs 17 14] at p5
  rw [hs 14 8] at p5
  rw [hs 8 7] at p5
  have p6 := h5 9 14 17 18 15
  rw [hs 18 15] at p6
  rw [hs 15 9] at p6
  have p7 := h5 10 15 18 16 11
  rw [hs 18 16] at p7
  rw [hs 16 11] at p7
  rw [hs 11 10] at p7
  have p8 := h5 12 16 18 17 13
  rw [hs 18 17] at p8
  rw [hs 17 13] at p8
  rw [hs 13 12] at p8
  have q0 := h1 0 3
  have q1 := h1 1 5
  have q2 := h1 2 7
  have q3 := h1 3 4
  have q4 := h1 1 4
  have q5 := h1 5 6
  have q6 := h1 2 6
  have q7 := h1 7 8
  have q8 := h1 0 8
  omega

end PlaneGraph.SharpProof
