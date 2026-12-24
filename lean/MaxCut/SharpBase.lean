module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Fintype.Sum

/-! # The examples: the ladder

A plane cubic multigraph with the vertices `0, …, 2 k - 1`: they form a cycle in this order, the chords
`{p, 2 k - p}` lie inside of the cycle, and the chord `{0, k}` lies outside.  Again it is given by an
involution `ι` of the half-edges `(p, j)`, `j : Fin 3`; the number `0` is the edge to `p - 1`, the
numbers `su p` and `cp p` are the edge to `p + 1` and the chord. -/

@[expose] public section

namespace PlaneGraph.SharpProof
variable {k : ℕ}

/-- the next vertex on the cycle -/
def sc (p : Fin (2 * k)) : Fin (2 * k) := if h : p.1 + 1 = 2 * k then ⟨0, by omega⟩ else ⟨p.1 + 1, by omega⟩
/-- the previous vertex on the cycle -/
def pr (p : Fin (2 * k)) : Fin (2 * k) := if h : p.1 = 0 then ⟨2 * k - 1, by omega⟩ else ⟨p.1 - 1, by omega⟩
/-- the other end of the chord -/
def ch (p : Fin (2 * k)) : Fin (2 * k) :=
  if h : p.1 = 0 then ⟨k, by omega⟩ else if h' : p.1 = k then ⟨0, by omega⟩ else ⟨2 * k - p.1, by omega⟩
/-- the number of the edge to the next vertex -/
def su (p : Fin (2 * k)) : Fin 3 := if p.1 = 0 ∨ p.1 = k then 1 else 2
/-- the number of the chord -/
def cp (p : Fin (2 * k)) : Fin 3 := if p.1 = 0 ∨ p.1 = k then 2 else 1

/-- the involution of the half-edges -/
def io (h : Fin (2 * k) × Fin 3) : Fin (2 * k) × Fin 3 :=
  if h.2 = 0 then (pr h.1, su (pr h.1)) else if h.2 = su h.1 then (sc h.1, 0) else (ch h.1, cp (ch h.1))

theorem sc_val (p : Fin (2 * k)) : (sc p).1 = if p.1 + 1 = 2 * k then 0 else p.1 + 1 := by
  unfold sc; split_ifs <;> rfl
theorem pr_val (p : Fin (2 * k)) : (pr p).1 = if p.1 = 0 then 2 * k - 1 else p.1 - 1 := by
  unfold pr; split_ifs <;> rfl
theorem ch_val (p : Fin (2 * k)) :
    (ch p).1 = if p.1 = 0 then k else if p.1 = k then 0 else 2 * k - p.1 := by
  unfold ch; split_ifs <;> rfl

theorem sc_pr (p : Fin (2 * k)) : sc (pr p) = p := by
  ext; rw [sc_val, pr_val]; split_ifs <;> omega
theorem pr_sc (p : Fin (2 * k)) : pr (sc p) = p := by
  ext; rw [pr_val, sc_val]; by_cases h : p.1 + 1 = 2 * k <;> simp [h]; omega
theorem ch_ch (p : Fin (2 * k)) : ch (ch p) = p := by
  ext; rw [ch_val, ch_val]; split_ifs <;> omega

theorem su_ne (p : Fin (2 * k)) : su p ≠ 0 := by unfold su; split_ifs <;> decide
theorem cp_ne (p : Fin (2 * k)) : cp p ≠ 0 := by unfold cp; split_ifs <;> decide
theorem cp_ne_su (p : Fin (2 * k)) : cp p ≠ su p := by unfold cp su; split_ifs <;> decide

theorem cases_half (p : Fin (2 * k)) (j : Fin 3) : j = 0 ∨ j = su p ∨ j = cp p := by
  unfold su cp; split_ifs <;> revert j <;> decide

theorem io_zero (p : Fin (2 * k)) : io (p, 0) = (pr p, su (pr p)) := rfl
theorem io_su (p : Fin (2 * k)) : io (p, su p) = (sc p, 0) := by simp [io, su_ne]
theorem io_cp (p : Fin (2 * k)) : io (p, cp p) = (ch p, cp (ch p)) := by simp [io, cp_ne, cp_ne_su]

theorem io_io (h : Fin (2 * k) × Fin 3) : io (io h) = h := by
  obtain ⟨p, j⟩ := h
  rcases cases_half p j with rfl | rfl | rfl
  · rw [io_zero, io_su, sc_pr]
  · rw [io_su, io_zero, pr_sc]
  · rw [io_cp, io_cp, ch_ch]

theorem io_loop (h : Fin (2 * k) × Fin 3) : (io h).1 ≠ h.1 := by
  obtain ⟨p, j⟩ := h
  intro e
  have e' := congrArg Fin.val e
  have := p.2
  rcases cases_half p j with rfl | rfl | rfl
  · rw [io_zero] at e'; simp only [pr_val] at e'; split_ifs at e' <;> omega
  · rw [io_su] at e'; simp only [sc_val] at e'; split_ifs at e' <;> omega
  · rw [io_cp] at e'; simp only [ch_val] at e'; split_ifs at e' <;> omega

/-! ### Connection -/

theorem run {α : Type*} {c : ℕ → α} {a b : ℕ} (h : ∀ i, a ≤ i → i < b → c i = c (i + 1)) :
    ∀ i, a ≤ i → i ≤ b → c i = c a := by
  intro i ha hb
  induction i, ha using Nat.le_induction with
  | base => rfl
  | succ i hi ih => rw [← h i hi (by omega), ih (by omega)]

/-- a function of the vertices as a function of the numbers -/
theorem exists_nat {α : Type*} (hk : 1 ≤ k) (c : Fin (2 * k) → α) :
    ∃ d : ℕ → α, ∀ p, c p = d p.1 := by
  refine ⟨fun n => if h : n < 2 * k then c ⟨n, h⟩ else c ⟨0, by omega⟩, fun p => ?_⟩
  simp [p.2]

/-- The ladder stays connected if one vertex is deleted. -/
theorem conn_vertex {α : Type*} (hk : 1 ≤ k) (c : Fin (2 * k) → α) (p₀ : Fin (2 * k))
    (h : ∀ x, x.1 ≠ p₀ → (io x).1 ≠ p₀ → c x.1 = c (io x).1) :
    ∀ p q, p ≠ p₀ → q ≠ p₀ → c p = c q := by
  obtain ⟨d, hd⟩ := exists_nat hk c
  have h1 : ∀ i, i + 1 < 2 * k → i ≠ p₀.1 → i + 1 ≠ p₀.1 → d i = d (i + 1) := by
    intro i hi h1 h2
    have := h (⟨i, by omega⟩, su (k := k) ⟨i, by omega⟩)
    rw [io_su] at this
    simp only [hd, sc_val, Fin.ext_iff, ne_eq] at this
    rw [ite_eq_right (show ¬ i + 1 = 2 * k by omega)] at this
    exact this h1 h2
  have h2 : 2 * k - 1 ≠ p₀.1 → 0 ≠ p₀.1 → d (2 * k - 1) = d 0 := by
    intro h1 h2
    have := h (⟨2 * k - 1, by omega⟩, su (k := k) ⟨2 * k - 1, by omega⟩)
    rw [io_su] at this
    simp only [hd, sc_val, Fin.ext_iff, ne_eq] at this
    rw [ite_eq_left (show 2 * k - 1 + 1 = 2 * k by omega)] at this
    exact this h1 h2
  have hlo : ∀ i, i < p₀.1 → d i = d 0 := fun i hi =>
    run (a := 0) (b := p₀.1 - 1) (fun i _ hi => h1 i (by omega) (by omega) (by omega)) i (by omega) (by omega)
  have hhi : ∀ i, p₀.1 < i → i < 2 * k → d i = d (2 * k - 1) := by
    intro i hi hi'
    have H := run (a := p₀.1 + 1) (b := 2 * k - 1)
      (fun i _ hi => h1 i (by omega) (by omega) (by omega))
    rw [H i (by omega) (by omega), H (2 * k - 1) (by omega) (by omega)]
  have key : ∀ p q : Fin (2 * k), p.1 < q.1 → p ≠ p₀ → q ≠ p₀ → d p.1 = d q.1 := by
    intro p q hpq hp hq
    rw [ne_eq, Fin.ext_iff] at hp hq
    have := q.2
    rcases Nat.lt_or_gt_of_ne hp with hp | hp <;> rcases Nat.lt_or_gt_of_ne hq with hq | hq
    · rw [hlo _ hp, hlo _ hq]
    · rw [hlo _ hp, hhi _ hq q.2, h2 (by omega) (by omega)]
    · omega
    · rw [hhi _ hp p.2, hhi _ hq q.2]
  intro p q hp hq
  rw [hd, hd]
  rcases Nat.lt_trichotomy p.1 q.1 with h | h | h
  · exact key p q h hp hq
  · rw [h]
  · exact (key q p h hq hp).symm

/-- The cycle stays connected if one edge is deleted. -/
theorem conn_cycle {α : Type*} (hk : 1 ≤ k) (c : Fin (2 * k) → α) (e : Fin (2 * k))
    (h : ∀ p, p ≠ e → c p = c (sc p)) : ∀ p q, c p = c q := by
  obtain ⟨d, hd⟩ := exists_nat hk c
  have h1 : ∀ i, i + 1 < 2 * k → i ≠ e.1 → d i = d (i + 1) := by
    intro i hi h1
    have := h ⟨i, by omega⟩ (by rw [ne_eq, Fin.ext_iff]; exact h1)
    simp only [hd, sc_val] at this
    rwa [ite_eq_right (by omega)] at this
  have h2 : 2 * k - 1 ≠ e.1 → d (2 * k - 1) = d 0 := by
    intro h1
    have := h ⟨2 * k - 1, by omega⟩ (by rw [ne_eq, Fin.ext_iff]; exact h1)
    simp only [hd, sc_val] at this
    rwa [ite_eq_left (by omega)] at this
  have he := e.2
  have key : ∀ p : Fin (2 * k), d p.1 = d 0 := by
    intro p
    have := p.2
    by_cases hp : p.1 ≤ e.1
    · exact run (a := 0) (b := e.1) (fun i _ hi => h1 i (by omega) (by omega)) p.1 (by omega) hp
    · have H := run (a := e.1 + 1) (b := 2 * k - 1) (fun i _ hi => h1 i (by omega) (by omega))
      rw [H p.1 (by omega) (by omega), ← H (2 * k - 1) (by omega) (by omega), h2 (by omega)]
  intro p q
  rw [hd, hd, key, key]

/-- The ladder stays connected if two edges of the cycle are deleted. -/
theorem conn_chords {α : Type*} (hk : 1 ≤ k) (c : Fin (2 * k) → α) (e e' : Fin (2 * k))
    (h : ∀ p, p ≠ e → p ≠ e' → c p = c (sc p)) (hc : ∀ p, c p = c (ch p)) : ∀ p q, c p = c q := by
  obtain ⟨d, hd⟩ := exists_nat hk c
  have h1 : ∀ i, i + 1 < 2 * k → i ≠ e.1 → i ≠ e'.1 → d i = d (i + 1) := by
    intro i hi h1 h2
    have := h ⟨i, by omega⟩ (by rw [ne_eq, Fin.ext_iff]; exact h1) (by rw [ne_eq, Fin.ext_iff]; exact h2)
    simp only [hd, sc_val] at this
    rwa [ite_eq_right (by omega)] at this
  have h2 : 2 * k - 1 ≠ e.1 → 2 * k - 1 ≠ e'.1 → d (2 * k - 1) = d 0 := by
    intro h1 h2
    have := h ⟨2 * k - 1, by omega⟩ (by rw [ne_eq, Fin.ext_iff]; exact h1)
      (by rw [ne_eq, Fin.ext_iff]; exact h2)
    simp only [hd, sc_val] at this
    rwa [ite_eq_left (by omega)] at this
  have h0 : d 0 = d k := by
    have := hc ⟨0, by omega⟩
    simpa only [hd, ch_val, ite_true] using this
  have h3 : ∀ i, 0 < i → i < k → d i = d (2 * k - i) := by
    intro i hi hi'
    have := hc ⟨i, by omega⟩
    simp only [hd, ch_val] at this
    rwa [ite_eq_right (by omega), ite_eq_right (by omega)] at this
  -- the step from `i` to `i + 1`, on one of the two sides
  have low : ∀ i, i < k → 2 * k - 1 - i ≠ e.1 → 2 * k - 1 - i ≠ e'.1 → d i = d (i + 1) := by
    intro i hi he he'
    have e1 : (0 < i ∧ d i = d (2 * k - 1 - i + 1)) ∨ i = 0 := by
      rcases Nat.eq_zero_or_pos i with h | h
      · exact Or.inr h
      · left; refine ⟨h, ?_⟩; rw [h3 i h hi]; congr 1; omega
    have e2 : d (i + 1) = d (2 * k - 1 - i) := by
      by_cases hh : i + 1 = k
      · congr 1; omega
      · rw [h3 (i + 1) (by omega) (by omega)]; congr 1; omega
    rcases e1 with ⟨hi0, e1⟩ | rfl
    · rw [e1, e2, h1 (2 * k - 1 - i) (by omega) he he']
    · rw [e2]; exact (h2 he he').symm
  have bad : ∃ j, j < k ∧ ∀ i, i < k → i ≠ j → d i = d (i + 1) := by
    by_cases hb : e.1 < k
    · refine ⟨e.1, hb, fun i hi hij => ?_⟩
      by_cases h' : i = e'.1
      · exact low i hi (by omega) (by omega)
      · exact h1 i (by omega) hij h'
    · refine ⟨2 * k - 1 - e.1, by have := e.2; omega, fun i hi hij => ?_⟩
      by_cases h' : i = e'.1
      · exact low i hi (by have := e.2; omega) (by omega)
      · exact h1 i (by omega) (by omega) h'
  obtain ⟨j, hj, hstep⟩ := bad
  have up : ∀ i, i ≤ k → d i = d 0 := by
    intro i hi
    by_cases hij : i ≤ j
    · exact run (a := 0) (b := j) (fun i _ hi => hstep i (by omega) (by omega)) i (by omega) hij
    · have H := run (a := j + 1) (b := k) (fun i _ hi => hstep i (by omega) (by omega))
      rw [H i (by omega) hi, ← H k (by omega) le_rfl, h0]
  have key : ∀ p : Fin (2 * k), d p.1 = d 0 := by
    intro p
    have := p.2
    by_cases hp : p.1 ≤ k
    · exact up _ hp
    · have := h3 (2 * k - p.1) (by omega) (by omega)
      rw [show 2 * k - (2 * k - p.1) = p.1 by omega] at this
      rw [← this, up _ (by omega)]
  intro p q
  rw [hd, hd, key, key]

/-- The ladder stays connected if two edges are deleted, each given by one of its half-edges. -/
theorem conn_edges {α : Type*} (hk : 1 ≤ k) (c : Fin (2 * k) → α) (a b : Fin (2 * k) × Fin 3)
    (h : ∀ x, x ≠ a → x ≠ b → io x ≠ a → io x ≠ b → c x.1 = c (io x).1) : ∀ p q, c p = c q := by
  -- a deleted half-edge belongs to one edge of the cycle or to a chord
  have side : ∀ a : Fin (2 * k) × Fin 3, ∃ e, (∀ p, p ≠ e → (p, su p) ≠ a ∧ (sc p, (0 : Fin 3)) ≠ a) ∧
      ((∀ p, (p, su p) ≠ a ∧ (sc p, (0 : Fin 3)) ≠ a) ∨ ∀ p, (p, cp p) ≠ a) := by
    rintro ⟨p, j⟩
    rcases cases_half p j with rfl | rfl | rfl
    · refine ⟨pr p, fun q hq => ⟨?_, ?_⟩, Or.inr fun q hq => cp_ne _ (congrArg Prod.snd hq)⟩
      · exact fun e => su_ne _ (congrArg Prod.snd e)
      · intro e; apply hq; have e1 : sc q = p := congrArg Prod.fst e
        rw [← e1, pr_sc]
    · refine ⟨p, fun q hq => ⟨?_, ?_⟩, Or.inr fun q hq => ?_⟩
      · exact fun e => hq (congrArg Prod.fst e)
      · exact fun e => su_ne p (congrArg Prod.snd e).symm
      · have e : q = p := congrArg Prod.fst hq
        subst e
        exact cp_ne_su _ (congrArg Prod.snd hq)
    · have H : ∀ q, (q, su q) ≠ (p, cp p) ∧ (sc q, (0 : Fin 3)) ≠ (p, cp p) := by
        refine fun q => ⟨fun hq => ?_, fun e => cp_ne p (congrArg Prod.snd e).symm⟩
        have e : q = p := congrArg Prod.fst hq
        subst e
        exact cp_ne_su _ (congrArg Prod.snd hq).symm
      exact ⟨p, fun q _ => H q, Or.inl H⟩
  obtain ⟨e, he, ha⟩ := side a
  obtain ⟨e', he', hb⟩ := side b
  have hs : ∀ p, ((p, su p) ≠ a ∧ (sc p, (0 : Fin 3)) ≠ a) → ((p, su p) ≠ b ∧ (sc p, (0 : Fin 3)) ≠ b) →
      c p = c (sc p) := by
    intro p h1 h2
    have := h (p, su p)
    rw [io_su] at this
    exact this h1.1 h2.1 h1.2 h2.2
  rcases ha with ha | ha
  · exact conn_cycle hk c e' fun p hp => hs p (ha p) (he' p hp)
  rcases hb with hb | hb
  · exact conn_cycle hk c e fun p hp => hs p (he p hp) (hb p)
  refine conn_chords hk c e e' (fun p h1 h2 => hs p (he p h1) (he' p h2)) fun p => ?_
  have := h (p, cp p)
  rw [io_cp] at this
  exact this (ha p) (hb p) (ha _) (hb _)

end PlaneGraph.SharpProof
