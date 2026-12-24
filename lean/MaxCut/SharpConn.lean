module

public import MaxCut.SharpGraph

/-! # The examples are 3-connected -/

@[expose] public section

namespace PlaneGraph.SharpProof

section General
variable {V : Type*} {G : SimpleGraph V}

/-- Two vertices are joined outside of `S` if every function that is constant along the edges outside of
`S` has the same value at both. -/
theorem reachable_of (S : Set V) (x y : (Sᶜ : Set V))
    (h : ∀ f : V → Prop, (∀ u v, G.Adj u v → u ∉ S → v ∉ S → f u = f v) → f x = f y) :
    (G.induce Sᶜ).Reachable x y := by
  have H := h (fun v => ∃ hv : v ∈ Sᶜ, (G.induce Sᶜ).Reachable x ⟨v, hv⟩) (by
    intro u v huv hu hv
    have e : (G.induce Sᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
    apply propext
    constructor
    · rintro ⟨_, h⟩
      exact ⟨hv, h.trans e.reachable⟩
    · rintro ⟨_, h⟩
      exact ⟨hu, h.trans e.symm.reachable⟩)
  have h2 : ∃ hv : y.1 ∈ Sᶜ, (G.induce Sᶜ).Reachable x ⟨y.1, hv⟩ := H ▸ ⟨x.2, SimpleGraph.Reachable.refl _⟩
  exact h2.2

theorem threeConnected_of [Finite V] (h3 : 3 < Nat.card V)
    (h : ∀ a b : V, ∀ f : V → Prop,
      (∀ u v, G.Adj u v → u ≠ a → u ≠ b → v ≠ a → v ≠ b → f u = f v) →
      ∀ x y, x ≠ a → x ≠ b → y ≠ a → y ≠ b → f x = f y) : ThreeConnected G := by
  refine ⟨h3, fun S hS _ => ?_⟩
  have hne : ∀ S : Set V, S.ncard ≤ 3 → ∃ v, v ∉ S := by
    intro S hS
    by_contra hh
    push Not at hh
    have : S = Set.univ := Set.eq_univ_of_forall hh
    rw [this, Set.ncard_univ] at hS
    omega
  obtain ⟨v, hv⟩ := hne S (by omega)
  have hpre : (G.induce Sᶜ).Preconnected := by
    intro x y
    apply reachable_of
    intro f hf
    have hx : x.1 ∉ S := x.2
    have hy : y.1 ∉ S := y.2
    rcases Nat.lt_or_ge S.ncard 1 with h0 | h0
    · have hS0 : S = ∅ := (Set.ncard_eq_zero).1 (by omega)
      obtain ⟨a, ha⟩ := hne {x.1, y.1} (by
        have := Set.ncard_insert_le x.1 {y.1}
        rw [Set.ncard_singleton] at this
        omega)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha
      refine h a a f (fun u v huv _ _ _ _ => hf u v huv ?_ ?_) x y (Ne.symm ha.1) (Ne.symm ha.1)
        (Ne.symm ha.2) (Ne.symm ha.2) <;> simp [hS0]
    · obtain ⟨a, b, rfl⟩ : ∃ a b, S = {a, b} := by
        rcases Nat.lt_or_ge S.ncard 2 with h1 | h1
        · obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 (show S.ncard = 1 by omega)
          exact ⟨a, a, by simp [ha]⟩
        · obtain ⟨a, b, -, hab⟩ := Set.ncard_eq_two.1 (show S.ncard = 2 by omega)
          exact ⟨a, b, hab⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx hy hf
      exact h a b f (fun u v huv h1 h2 h3 h4 => hf u v huv ⟨h1, h2⟩ ⟨h3, h4⟩) x y hx.1 hx.2 hy.1 hy.2
  have : Nonempty (Sᶜ : Set V) := ⟨⟨v, hv⟩⟩
  exact ⟨hpre⟩

theorem connected_of_three (h : ThreeConnected G) : G.Connected := by
  have h0 := h.2 ∅ (by simp) Set.finite_empty
  refine h0.map (SimpleGraph.Embedding.induce (∅ᶜ : Set V)).toHom ?_
  intro v
  exact ⟨⟨v, by simp⟩, rfl⟩

end General

variable {k : ℕ} {α : Type*}

theorem ex_ne : ∀ a b : Fin 19, ∃ x, x ≠ a ∧ x ≠ b := by decide

/-- A piece stays connected if one vertex is deleted. -/
theorem piece_const {g : Fin 19 → α} {D : Fin 19 → Prop}
    (h : ∀ x y, Pa x y → ¬ D x → ¬ D y → g x = g y) (hD : ∃ e, ∀ x, D x → x = e) :
    ∀ y z, ¬ D y → ¬ D z → g y = g z := by
  intro y z hy hz
  have key : ∀ e, (∀ x, D x → x = e) → y ≠ e → z ≠ e → g y = g z := by
    intro e he h1 h2
    obtain ⟨j, hj, hj'⟩ := path_one y z e h1 h2
    have a1 := walk_const h _ _ _ (path_walk y j) hy fun x hx hd => hj (he x hd ▸ hx)
    have a2 := walk_const h _ _ _ (path_walk z j) hz fun x hx hd => hj' (he x hd ▸ hx)
    exact a1.1.trans a2.1.symm
  obtain ⟨e, he⟩ := hD
  by_cases h1 : (∀ x, ¬ D x)
  · obtain ⟨e', h2, h3⟩ := ex_ne y z
    exact key e' (fun x hx => absurd hx (h1 x)) (Ne.symm h2) (Ne.symm h3)
  · push Not at h1
    obtain ⟨x, hx⟩ := h1
    have : D e := he x hx ▸ hx
    exact key e he (fun e' => hy (e' ▸ this)) (fun e' => hz (e' ▸ this))

theorem conn (hk : 1 ≤ k) (a b : Vx k) (f : Vx k → α)
    (h : ∀ u v, (M k).graph.Adj u v → u ≠ a → u ≠ b → v ≠ a → v ≠ b → f u = f v) :
    ∀ x y, x ≠ a → x ≠ b → y ≠ a → y ≠ b → f x = f y := by
  -- inside of one piece
  have hin : ∀ p, ∀ x y, Pa x y → ¬ ((p, x) = a ∨ (p, x) = b) → ¬ ((p, y) = a ∨ (p, y) = b) →
      f (p, x) = f (p, y) := by
    intro p x y hxy hx hy
    rw [not_or] at hx hy
    exact h _ _ (adj_of_Pa p hxy) hx.1 hx.2 hy.1 hy.2
  have hout : ∀ y : Fin (2 * k) × Fin 3, (y.1, pv y.2) ≠ a → (y.1, pv y.2) ≠ b →
      ((io y).1, pv (io y).2) ≠ a → ((io y).1, pv (io y).2) ≠ b →
      f (y.1, pv y.2) = f ((io y).1, pv (io y).2) := fun y => h _ _ (adj_out y)
  -- a vertex that is left in each piece
  have hw : ∀ p : Fin (2 * k), ∃ x, (p, x) ≠ a ∧ (p, x) ≠ b := by
    intro p
    obtain ⟨x, h1, h2⟩ := ex_ne a.2 b.2
    exact ⟨x, fun e => h1 (congrArg Prod.snd e), fun e => h2 (congrArg Prod.snd e)⟩
  choose w hw1 hw2 using hw
  have hone : ∀ p, (∃ e, ∀ x, ((p, x) = a ∨ (p, x) = b) → x = e) →
      ∀ x, (p, x) ≠ a → (p, x) ≠ b → f (p, x) = f (p, w p) := by
    intro p hp x h1 h2
    exact piece_const (hin p) hp x (w p) (not_or.2 ⟨h1, h2⟩) (not_or.2 ⟨hw1 p, hw2 p⟩)
  by_cases hab : a.1 = b.1
  · -- both deleted vertices lie in one piece
    have hfree : ∀ p, p ≠ a.1 → ∀ x, (p, x) ≠ a ∧ (p, x) ≠ b := by
      intro p hp x
      exact ⟨fun e => hp (congrArg Prod.fst e), fun e => hp ((congrArg Prod.fst e).trans hab.symm)⟩
    have hfull : ∀ p, p ≠ a.1 → ∀ x, f (p, x) = f (p, w p) := by
      intro p hp x
      refine hone p ⟨0, fun x hx => ?_⟩ x (hfree p hp x).1 (hfree p hp x).2
      exact absurd hx (not_or.2 (hfree p hp x))
    have hring := conn_vertex hk (fun p => f (p, w p)) a.1 (by
      intro y h1 h2
      have := hout y (hfree _ h1 _).1 (hfree _ h1 _).2 (hfree _ h2 _).1 (hfree _ h2 _).2
      rwa [hfull _ h1, hfull _ h2] at this)
    -- every vertex is joined to a vertex in another piece
    have hesc : ∀ v : Vx k, v ≠ a → v ≠ b → ∃ q, q ≠ a.1 ∧ f v = f (q, w q) := by
      rintro ⟨p, x⟩ h1 h2
      by_cases hp : p = a.1
      · subst hp
        have h1' : x ≠ a.2 := by rintro rfl; exact h1 rfl
        have h2' : x ≠ b.2 := by rintro rfl; exact h2 (Prod.ext hab rfl)
        obtain ⟨j, hj, hj'⟩ := path_two x a.2 b.2 h1' h2'
        have hwalk := walk_const (g := fun x => f (a.1, x)) (hin a.1) _ _ _ (path_walk x j)
          (not_or.2 ⟨h1, h2⟩) (by
            rintro y hy (e | e)
            · exact hj (congrArg Prod.snd e ▸ hy)
            · exact hj' (congrArg Prod.snd e ▸ hy))
        obtain ⟨e1, e2⟩ := hwalk
        rw [not_or] at e2
        have hl := io_loop (a.1, j)
        have hf := hfree (io (a.1, j)).1 hl
        have := hout (a.1, j) e2.1 e2.2 (hf _).1 (hf _).2
        exact ⟨_, hl, e1.trans (this.trans (hfull _ hl _))⟩
      · exact ⟨p, hp, hfull p hp x⟩
    intro x y h1 h2 h3 h4
    obtain ⟨p, hp, ep⟩ := hesc x h1 h2
    obtain ⟨q, hq, eq⟩ := hesc y h3 h4
    rw [ep, eq]
    exact hring p q hp hq
  · -- at most one deleted vertex in every piece
    have hfull : ∀ v : Vx k, v ≠ a → v ≠ b → f v = f (v.1, w v.1) := by
      rintro ⟨p, x⟩ h1 h2
      refine hone p ?_ x h1 h2
      by_cases hp : p = a.1
      · refine ⟨a.2, fun y hy => ?_⟩
        rcases hy with e | e
        · exact congrArg Prod.snd e
        · exact absurd (hp.symm.trans (congrArg Prod.fst e)) hab
      · refine ⟨b.2, fun y hy => ?_⟩
        rcases hy with e | e
        · exact absurd (congrArg Prod.fst e) hp
        · exact congrArg Prod.snd e
    have hport : ∀ (c : Vx k) (y : Fin (2 * k) × Fin 3), y ≠ (c.1, po c.2) → (y.1, pv y.2) ≠ c := by
      rintro c y hy rfl
      exact hy (Prod.ext rfl (po_pv y.2).symm)
    have hring := conn_edges hk (fun p => f (p, w p)) (a.1, po a.2) (b.1, po b.2) (by
      intro y h1 h2 h3 h4
      have e1 := hport a y h1
      have e2 := hport b y h2
      have e3 := hport a _ h3
      have e4 := hport b _ h4
      have := hout y e1 e2 e3 e4
      rwa [hfull _ e1 e2, hfull _ e3 e4] at this)
    intro x y h1 h2 h3 h4
    rw [hfull x h1 h2, hfull y h3 h4]
    exact hring _ _

theorem threeConnected (hk : 1 ≤ k) : ThreeConnected (M k).graph := by
  apply threeConnected_of
  · simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]; omega
  · exact fun a b f h => conn hk a b f h

end PlaneGraph.SharpProof
