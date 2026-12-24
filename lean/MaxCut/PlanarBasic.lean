module

public import MaxCut.Defs
public import Mathlib.Tactic

/-! # Planar part, 1: faces of a triangulation and the sides of a set of vertices -/

@[expose] public section

namespace PlaneGraph.PlanarProof
open SimpleGraph
variable {V : Type*} {H : SimpleGraph V} {R : Rotation H}

/-- What this part uses of a triangulation: the faces are triangles, and Euler's formula for every
set of edges. -/
structure Tri (H : SimpleGraph V) (R : Rotation H) : Prop where
  connected : H.Connected
  four : 4 ≤ Nat.card V
  three : ∀ d, R.along (R.along (R.along d)) = d
  euler : ∀ A ⊆ H.edgeSet, Nat.card (fromEdgeSet A).ConnectedComponent + A.ncard + 1 =
    Nat.card V + Nat.card (Quot (R.dualRel A))

theorem along_fst (R : Rotation H) (d : H.Dart) : (R.along d).fst = d.snd := by
  unfold Rotation.along; rw [R.fst_next]; rfl

theorem next_eq (R : Rotation H) (d : H.Dart) : R.next d = R.along d.symm := by
  simp [Rotation.along]

theorem Tri.along2_snd (t : Tri H R) (d : H.Dart) : (R.along (R.along d)).snd = d.fst := by
  rw [← along_fst, t.three]

theorem adj_third (R : Rotation H) (d : H.Dart) : H.Adj d.snd (R.along d).snd := by
  have h := (R.along d).adj
  rwa [along_fst] at h

theorem Tri.adj_third' (t : Tri H R) (d : H.Dart) : H.Adj (R.along d).snd d.fst := by
  have h := (R.along (R.along d)).adj
  rwa [along_fst, t.along2_snd] at h

theorem Tri.face_eq (t : Tri H R) (d : H.Dart) :
    R.face d = {d, R.along d, R.along (R.along d)} := by
  ext e
  constructor
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h | h <;> rw [h] <;> simp [t.three]
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

theorem mem_face_self (R : Rotation H) (d : H.Dart) : d ∈ R.face d := ⟨0, rfl⟩

theorem mem_face_along (R : Rotation H) (d : H.Dart) : R.along d ∈ R.face d := ⟨1, rfl⟩

theorem Tri.face_along (t : Tri H R) (d : H.Dart) : R.face (R.along d) = R.face d := by
  rw [t.face_eq, t.face_eq, t.three]
  ext e
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

theorem Tri.face_of_mem (t : Tri H R) {d e : H.Dart} (h : e ∈ R.face d) : R.face e = R.face d := by
  rw [t.face_eq] at h
  rcases h with rfl | rfl | rfl
  · rfl
  · exact t.face_along d
  · rw [t.face_along, t.face_along]

/-! ### Sides -/

theorem side_notMem {X K : Set V} (h : IsSide H X K) {v : V} (hv : v ∈ K) : v ∉ X := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨w, -, rfl⟩ := hv
  exact w.2

theorem side_adj {X K : Set V} (h : IsSide H X K) {u v : V} (hu : u ∈ K) (hv : v ∉ X)
    (ha : H.Adj u v) : v ∈ K := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨w, hw, rfl⟩ := hu
  refine ⟨⟨v, hv⟩, ?_, rfl⟩
  refine c.mem_supp_of_adj_mem_supp hw ?_
  simpa using ha

theorem side_eq {X K K' : Set V} (h : IsSide H X K) (h' : IsSide H X K') {v : V} (hv : v ∈ K)
    (hv' : v ∈ K') : K = K' := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨c', rfl⟩ := h'
  obtain ⟨w, hw, rfl⟩ := hv
  obtain ⟨w', hw', he⟩ := hv'
  obtain rfl := Subtype.ext he
  rw [ConnectedComponent.eq_of_common_vertex hw hw']

theorem side_exists {X : Set V} {v : V} (hv : v ∉ X) : ∃ K, IsSide H X K ∧ v ∈ K :=
  ⟨_, ⟨(H.induce Xᶜ).connectedComponentMk ⟨v, hv⟩, rfl⟩, ⟨v, hv⟩, rfl, rfl⟩

theorem side_nonempty {X K : Set V} (h : IsSide H X K) : K.Nonempty := by
  obtain ⟨c, rfl⟩ := h
  exact c.nonempty_supp.image _

theorem reachable_closed {W : Type*} {G : SimpleGraph W} {P : W → Prop}
    (hP : ∀ a b, G.Adj a b → P a → P b) {a b : W} (h : G.Reachable a b) (ha : P a) : P b := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ha
  | cons hadj _ ih => exact ih (hP _ _ hadj ha)

theorem side_closed {X K : Set V} (h : IsSide H X K) {P : V → Prop}
    (hP : ∀ a b, a ∉ X → b ∉ X → H.Adj a b → P a → P b) {u v : V} (hu : u ∈ K) (hv : v ∈ K)
    (h0 : P u) : P v := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨u, hu, rfl⟩ := hu
  obtain ⟨v, hv, rfl⟩ := hv
  refine reachable_closed (P := fun w : ↥Xᶜ => P w.1) ?_ (c.reachable_of_mem_supp hu hv) h0
  intro a b hab
  exact hP _ _ a.2 b.2 (by simpa using hab)

theorem nbr_subset {X K : Set V} (h : IsSide H X K) : nbr H K ⊆ X := by
  rintro v ⟨hv, u, hu, ha⟩
  by_contra hX
  exact hv (side_adj h hu hX ha)

theorem ncard_sides (H : SimpleGraph V) (X : Set V) :
    {K | IsSide H X K}.ncard = Nat.card (H.induce Xᶜ).ConnectedComponent := by
  have : {K | IsSide H X K} =
      Set.range fun c : (H.induce Xᶜ).ConnectedComponent => Subtype.val '' c.supp := by
    ext K; constructor
    · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩
  rw [this]
  refine Set.ncard_range_of_injective ?_
  intro c c' h
  exact ConnectedComponent.supp_injective (Set.image_injective.2 Subtype.val_injective h)

/-! ### The lemma about the edges around one vertex -/

/-- If a neighbor of `x` lies in the side `K`, then all neighbors do, or some edge from `x` to
another vertex of `X` has a vertex of `K` on its left. -/
theorem Tri.around (t : Tri H R) [Finite V] {X K : Set V} (hK : IsSide H X K) {x : V}
    (hx : x ∈ nbr H K) :
    (∀ y, H.Adj x y → y ∈ K) ∨ ∃ d : H.Dart, d.fst = x ∧ d.snd ∈ X ∧ (R.along d).snd ∈ K := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨y, hxy, hy⟩, hcon⟩ := hcon
  obtain ⟨-, u, hu, hux⟩ := hx
  have step : ∀ d : H.Dart, d.fst = x → d.snd ∈ K → (R.next d).snd ∈ K := by
    intro d hd hdK
    have h1 : H.Adj d.fst (R.next d).snd := by
      have := (R.next d).adj
      rwa [R.fst_next] at this
    have h2 : (R.along (R.next d)).snd = d.snd := by
      rw [next_eq, t.along2_snd]; rfl
    have h3 : H.Adj d.snd (R.next d).snd := by
      have := adj_third R (R.next d)
      rw [h2] at this
      exact this.symm
    by_cases hX : (R.next d).snd ∈ X
    · exact absurd (h2 ▸ hdK) (hcon _ ((R.fst_next d).trans hd) hX)
    · exact side_adj hK hdK hX h3
  let d0 : H.Dart := ⟨(x, u), hux.symm⟩
  have hs := R.sameCycle d0 ⟨(x, y), hxy⟩ rfl
  obtain ⟨i, -, hi⟩ := hs.exists_pow_eq'
  have key : ∀ i : ℕ, ((R.next ^ i) d0).fst = x ∧ ((R.next ^ i) d0).snd ∈ K := by
    intro i
    induction i with
    | zero => exact ⟨rfl, hu⟩
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ⟨(R.fst_next _).trans ih.1, step _ ih.1 ih.2⟩
  have := (key i).2
  rw [hi] at this
  exact hy this

end PlaneGraph.PlanarProof
