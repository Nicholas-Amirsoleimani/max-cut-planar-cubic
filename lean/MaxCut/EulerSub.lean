module

public import MaxCut.EulerBase
public import Mathlib.Tactic.Push

/-! # Euler's formula for every set of edges of a connected plane graph (`euler_sub`)

The edges are added to `A` one by one.  Each step changes the difference
`components of (V, A) + |A| - components of the dual graph` by 0 or 1 (`step`); the value for `∅` and
the value for all edges agree by Euler's formula. -/

@[expose] public section

namespace PlaneGraph.EulerProof
open SimpleGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- If the faces on both sides of `d` are not connected in the dual graph without the edges of
`A` and `d`, then the ends of `d` are connected by edges of `A`. -/
theorem reachable_of_dual (R : Rotation G) (A : Set (Sym2 V)) (d : G.Dart)
    (h : Quot.mk (R.dualRel (insert d.edge A)) (toFace R d) ≠
      Quot.mk (R.dualRel (insert d.edge A)) (toFace R d.symm)) :
    (fromEdgeSet A).Reachable d.fst d.snd := by
  refine crossing R A d
    (fun x => Quot.mk (R.dualRel (insert d.edge A)) (toFace R d) = Quot.mk _ (toFace R x))
    (fun v => (fromEdgeSet A).Reachable d.fst v) ?_ ?_ rfl h ?_ (Reachable.refl _)
  · intro x
    have : toFace R (R.along x) = toFace R x := Subtype.ext (face_along R x)
    simp only [this]
  · intro x hx hxd
    have : Quot.mk (R.dualRel (insert d.edge A)) (toFace R x) = Quot.mk _ (toFace R x.symm) :=
      Quot.sound ⟨x, by simp [hx, hxd], rfl, rfl⟩
    simp only [this]
  · intro x hx
    have hadj : (fromEdgeSet A).Adj x.fst x.snd := (fromEdgeSet_adj A).2 ⟨hx, x.fst_ne_snd⟩
    exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩

/-- One more edge. -/
theorem step (R : Rotation G) (A : Set (Sym2 V)) (e : Sym2 V) (he : e ∈ G.edgeSet) :
    Nat.card (Quot (fromEdgeSet A).Adj) + A.ncard + Nat.card (Quot (R.dualRel (insert e A))) ≤
      Nat.card (Quot (fromEdgeSet (insert e A)).Adj) + (insert e A).ncard +
        Nat.card (Quot (R.dualRel A)) := by
  by_cases heA : e ∈ A
  · rw [Set.insert_eq_of_mem heA]
  rw [Set.ncard_insert_of_notMem heA (Set.toFinite A)]
  obtain ⟨d, rfl⟩ : ∃ d : G.Dart, d.edge = e := by
    induction e with
    | _ x y => exact ⟨⟨(x, y), he⟩, rfl⟩
  -- the components of `(V, A)`
  have hc : ∀ x y, (fromEdgeSet (insert d.edge A)).Adj x y →
      Quot.mk (fromEdgeSet A).Adj x = Quot.mk _ y ∨
        (x = d.fst ∧ y = d.snd) ∨ (x = d.snd ∧ y = d.fst) := by
    intro x y hxy
    rw [fromEdgeSet_adj] at hxy
    obtain ⟨h | h, hne⟩ := hxy
    · right
      have := Sym2.eq_iff.1 (h : s(x, y) = s(d.fst, d.snd))
      exact this
    · left
      exact Quot.sound ((fromEdgeSet_adj A).2 ⟨h, hne⟩)
  -- the components of the dual graph
  have hs : ∀ f f', R.dualRel A f f' →
      Quot.mk (R.dualRel (insert d.edge A)) f = Quot.mk _ f' ∨
        (f = toFace R d ∧ f' = toFace R d.symm) ∨ (f = toFace R d.symm ∧ f' = toFace R d) := by
    rintro f f' ⟨x, hxA, hf, hf'⟩
    by_cases hxd : x.edge = d.edge
    · right
      rcases (dart_edge_eq_iff x d).1 hxd with rfl | rfl
      · exact Or.inl ⟨Subtype.ext hf.symm, Subtype.ext hf'.symm⟩
      · rw [Dart.symm_symm] at hf'
        exact Or.inr ⟨Subtype.ext hf.symm, Subtype.ext hf'.symm⟩
    · left
      exact Quot.sound ⟨x, by simp [hxA, hxd], hf, hf'⟩
  by_cases h : Quot.mk (R.dualRel (insert d.edge A)) (toFace R d) =
      Quot.mk (R.dualRel (insert d.edge A)) (toFace R d.symm)
  · have h1 := card_quot_le_succ _ _ _ _ hc
    have h2 := card_quot_le (R.dualRel (insert d.edge A)) (R.dualRel A) fun f f' hff => by
      rcases hs f f' hff with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h', h, h.symm]
    omega
  · have hr : Quot.mk (fromEdgeSet A).Adj d.fst = Quot.mk _ d.snd := by
      obtain ⟨p⟩ := reachable_of_dual R A d h
      generalize d.fst = x, d.snd = y at p
      induction p with
      | nil => rfl
      | cons h _ ih => exact (Quot.sound h).trans ih
    have h1 := card_quot_le (fromEdgeSet A).Adj (fromEdgeSet (insert d.edge A)).Adj
      fun x y hxy => by
        rcases hc x y hxy with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [h', hr, hr.symm]
    have h2 := card_quot_le_succ _ _ _ _ hs
    omega

/-- Many more edges. -/
theorem steps (R : Rotation G) (A B : Set (Sym2 V)) (hB : B ⊆ G.edgeSet) :
    Nat.card (Quot (fromEdgeSet A).Adj) + A.ncard + Nat.card (Quot (R.dualRel (A ∪ B))) ≤
      Nat.card (Quot (fromEdgeSet (A ∪ B)).Adj) + (A ∪ B).ncard +
        Nat.card (Quot (R.dualRel A)) := by
  have key : ∀ (B : Set (Sym2 V)) (_ : B.Finite), B ⊆ G.edgeSet →
      Nat.card (Quot (fromEdgeSet A).Adj) + A.ncard + Nat.card (Quot (R.dualRel (A ∪ B))) ≤
        Nat.card (Quot (fromEdgeSet (A ∪ B)).Adj) + (A ∪ B).ncard +
          Nat.card (Quot (R.dualRel A)) := by
    intro B hf
    induction B, hf using Set.Finite.induction_on with
    | empty => intro _; rw [Set.union_empty]
    | @insert e B _ _ ih =>
      intro h
      rw [Set.insert_subset_iff] at h
      have h1 := ih h.2
      have h2 := step R (A ∪ B) e h.1
      rw [Set.union_insert]
      omega
  exact key B (Set.toFinite B) hB

/-- The dual graph of a connected graph is connected. -/
theorem dual_connected (hG : G.Connected) (R : Rotation G) :
    Nat.card (Quot (R.dualRel ∅)) ≤ 1 := by
  let m : G.Dart → Quot (R.dualRel ∅) := fun x => Quot.mk _ (toFace R x)
  have hsymm : ∀ x, m x = m x.symm := fun x =>
    Quot.sound ⟨x, Set.notMem_empty _, rfl, rfl⟩
  have hnext : ∀ x, m (R.next x) = m x := fun x => by
    have : toFace R (R.next x) = toFace R x.symm := Subtype.ext (face_next R x)
    exact (congrArg (Quot.mk _) this).trans (hsymm x).symm
  have hpow : ∀ (k : ℕ) x, m ((R.next ^ k) x) = m x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply, hnext, ih]
  have hvert : ∀ x y : G.Dart, x.fst = y.fst → m x = m y := by
    intro x y hxy
    obtain ⟨k, hk⟩ := (R.sameCycle x y hxy).exists_nat_pow_eq
    rw [← hk, hpow]
  have hreach : ∀ u v : V, G.Reachable u v → ∀ x y : G.Dart, x.fst = u → y.fst = v → m x = m y := by
    rintro u v ⟨p⟩
    induction p with
    | nil => intro x y hx hy; exact hvert x y (hx.trans hy.symm)
    | @cons u w v h _ ih =>
      intro x y hx hy
      let z : G.Dart := ⟨(u, w), h⟩
      exact ((hvert x z hx).trans (hsymm z)).trans (ih z.symm y rfl hy)
  rw [Finite.card_le_one_iff_subsingleton]
  constructor
  rintro ⟨⟨_, x, rfl⟩⟩ ⟨⟨_, y, rfl⟩⟩
  exact hreach _ _ (hG.preconnected x.fst y.fst) x y rfl rfl

/-- Euler's formula for every set `A` of edges of a connected plane graph: the components of `(V, A)`,
and the components of the dual graph that are left if the edges in `A` are not crossed. -/
theorem euler_sub {G : SimpleGraph V} (hG : G.Connected) (R : Rotation G) (hR : R.IsPlane)
    (A : Set (Sym2 V)) (hA : A ⊆ G.edgeSet) :
    Nat.card (SimpleGraph.fromEdgeSet A).ConnectedComponent + A.ncard + 1 =
      Nat.card V + Nat.card (Quot (R.dualRel A)) := by
  rw [card_component]
  have h1 := steps R ∅ A hA
  have h2 := steps R A G.edgeSet subset_rfl
  rw [Set.empty_union, Set.ncard_empty] at h1
  rw [Set.union_eq_self_of_subset_left hA] at h2
  have h3 := dual_connected hG R
  have h4 : Nat.card V ≤ Nat.card (Quot (fromEdgeSet (∅ : Set (Sym2 V))).Adj) := by
    refine Nat.card_le_card_of_surjective (Quot.lift id fun x y h => ?_) fun x => ⟨Quot.mk _ x, rfl⟩
    exact absurd ((fromEdgeSet_adj _).1 h).1 (Set.notMem_empty _)
  have h5 : Nat.card (Quot (fromEdgeSet G.edgeSet).Adj) ≤ 1 := by
    rw [← card_component, fromEdgeSet_edgeSet, Finite.card_le_one_iff_subsingleton]
    exact hG.preconnected.subsingleton_connectedComponent
  have h6 : R.faces.ncard ≤ Nat.card (Quot (R.dualRel G.edgeSet)) := by
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_le_card_of_surjective (Quot.lift id fun x y h => ?_) fun x => ⟨Quot.mk _ x, rfl⟩
    obtain ⟨d, hd, -⟩ := h
    exact absurd d.edge_mem hd
  have h7 : Nat.card V + R.faces.ncard = G.edgeSet.ncard + 2 := hR
  omega

end PlaneGraph.EulerProof
