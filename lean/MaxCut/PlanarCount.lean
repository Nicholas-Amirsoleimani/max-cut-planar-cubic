module

public import MaxCut.PlanarDual
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # Planar part, 3: counting the directed edges inside `X`, and the main inequality -/

@[expose] public section

namespace PlaneGraph.PlanarProof
open SimpleGraph
variable {V : Type*} {H : SimpleGraph V} {R : Rotation H}

/-- The vertices of `X` without a neighbor in `X`. -/
def lonely (H : SimpleGraph V) (X : Set V) : Set V := {x ∈ X | ∀ y ∈ X, ¬ H.Adj x y}

theorem inner_adj {X : Set V} {u v : V} :
    (fromEdgeSet (inner H X)).Adj u v ↔ H.Adj u v ∧ u ∈ X ∧ v ∈ X := by
  simp only [fromEdgeSet_adj, inner, Set.mem_ofPred_eq, mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp,
    forall_eq]
  exact ⟨fun h => h.1, fun h => ⟨h, h.1.ne⟩⟩

/-- Lower bound for the number of components of a graph: a set in which of any two vertices one is
isolated. -/
theorem le_card_comps [Finite V] (G : SimpleGraph V) (J : Set V)
    (hJ : ∀ a ∈ J, ∀ b ∈ J, a ≠ b → (∀ w, ¬ G.Adj a w) ∨ (∀ w, ¬ G.Adj b w)) :
    J.ncard ≤ Nat.card G.ConnectedComponent := by
  rw [← Set.ncard_univ]
  refine Set.ncard_le_ncard_of_injOn G.connectedComponentMk (fun _ _ => Set.mem_univ _) ?_
  intro a ha b hb hab
  have hr : G.Reachable a b := ConnectedComponent.exact hab
  by_contra hne
  have key : ∀ a b, (∀ w, ¬ G.Adj a w) → G.Reachable a b → b = a := by
    intro a b h hr
    refine reachable_closed (P := fun w => w = a) ?_ hr rfl
    rintro x y hxy rfl
    exact absurd hxy (h y)
  rcases hJ a ha b hb hne with h | h
  · exact hne (key a b h hr).symm
  · exact hne (key b a h hr.symm)

/-- Upper bound for the number of components. -/
theorem card_comps_le [Finite V] (G : SimpleGraph V) (J : Set V)
    (hJ : ∀ v ∈ J, ∃ w ∉ J, G.Reachable v w) :
    Nat.card G.ConnectedComponent + J.ncard ≤ Nat.card V := by
  rw [← Set.ncard_add_ncard_compl J, add_comm, ← Set.ncard_univ]
  refine Nat.add_le_add_left ?_ _
  have : (Set.univ : Set G.ConnectedComponent) = G.connectedComponentMk '' Jᶜ := by
    symm; rw [Set.eq_univ_iff_forall]
    refine ConnectedComponent.ind fun v => ?_
    by_cases hv : v ∈ J
    · obtain ⟨w, hw, h⟩ := hJ v hv
      exact ⟨w, hw, ConnectedComponent.sound h.symm⟩
    · exact ⟨v, hv, rfl⟩
  rw [this]
  exact Set.ncard_image_le

theorem comps_inner [Finite V] {X : Set V} (hX : 2 ≤ X.ncard) :
    2 * Nat.card V + 2 + (lonely H X).ncard ≤
      2 * Nat.card (fromEdgeSet (inner H X)).ConnectedComponent + 2 * X.ncard := by
  have hI : lonely H X ⊆ X := fun x hx => hx.1
  have hn := Set.ncard_add_ncard_compl X
  have iso1 : ∀ a ∈ Xᶜ ∪ lonely H X, ∀ w, ¬ (fromEdgeSet (inner H X)).Adj a w := by
    rintro a (ha | ha) w h
    · exact ha (inner_adj.1 h).2.1
    · exact ha.2 w (inner_adj.1 h).2.2 (inner_adj.1 h).1
  have hc : (Xᶜ ∪ lonely H X).ncard = Xᶜ.ncard + (lonely H X).ncard :=
    Set.ncard_union_eq (Set.disjoint_left.2 fun a ha h => ha (hI h))
  have h1 := le_card_comps (fromEdgeSet (inner H X)) (Xᶜ ∪ lonely H X)
    fun a ha b _ _ => Or.inl (iso1 a ha)
  by_cases he : lonely H X = X
  · have he' : (lonely H X).ncard = X.ncard := by rw [he]
    omega
  · obtain ⟨x, hx, hxI⟩ := Set.exists_of_ssubset (hI.ssubset_of_ne he)
    have h2 := le_card_comps (fromEdgeSet (inner H X)) (insert x (Xᶜ ∪ lonely H X)) (by
      rintro a (rfl | ha) b (rfl | hb) hab
      · exact absurd rfl hab
      · exact Or.inr (iso1 b hb)
      · exact Or.inl (iso1 a ha)
      · exact Or.inl (iso1 a ha))
    rw [Set.ncard_insert_of_notMem (by rintro (h | h); exacts [h hx, hxI h])] at h2
    omega

/-! ### Directed edges -/

/-- The directed edges inside `X` with the third vertex of the face in `X`. -/
def dartsIn (R : Rotation H) (X : Set V) : Set H.Dart :=
  {d | d.fst ∈ X ∧ d.snd ∈ X ∧ (R.along d).snd ∈ X}

/-- The directed edges inside `X` with the third vertex of the face outside `X`. -/
def dartsOut (R : Rotation H) (X : Set V) : Set H.Dart :=
  {d | d.fst ∈ X ∧ d.snd ∈ X ∧ (R.along d).snd ∉ X}

theorem darts_le [Finite V] (X : Set V) :
    (dartsIn R X).ncard + (dartsOut R X).ncard ≤ 2 * (inner H X).ncard := by
  classical
  have hu : (dartsIn R X ∪ dartsOut R X).ncard = (dartsIn R X).ncard + (dartsOut R X).ncard :=
    Set.ncard_union_eq (Set.disjoint_left.2 fun d h h' => h'.2.2 h.2.2)
  rw [← hu, Set.ncard_eq_toFinset_card _ (Set.toFinite _),
    Set.ncard_eq_toFinset_card (inner H X) (Set.toFinite _)]
  refine Finset.card_le_mul_card_image_of_maps_to (f := Dart.edge) ?_ 2 ?_
  · intro d hd
    simp only [Set.Finite.mem_toFinset, Finset.mem_coe] at hd ⊢
    rw [edge_mem_inner]
    rcases hd with hd | hd <;> exact ⟨hd.1, hd.2.1⟩
  · intro e he
    by_cases h : ∃ d : H.Dart, d.edge = e
    · obtain ⟨d, rfl⟩ := h
      refine (Finset.card_le_card (t := {d, d.symm}) ?_).trans Finset.card_le_two
      intro d' hd'
      simp only [Finset.mem_filter] at hd'
      simpa using (dart_edge_eq_iff d' d).1 hd'.2
    · push Not at h
      rw [Finset.card_eq_zero.2]
      · omega
      · rw [Finset.filter_eq_empty_iff]
        exact fun d _ => h d

theorem Tri.face_three (t : Tri H R) (d : H.Dart) : (R.face d).ncard = 3 := by
  rw [t.face_eq, Set.ncard_eq_three]
  have h1 := along_fst R d
  have h2 := along_fst R (R.along d)
  refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;> intro h
  · have := d.adj.ne; rw [← h1, ← h] at this; exact this rfl
  · have := (t.adj_third' d).ne; rw [← h2, ← h] at this; exact this rfl
  · have := (adj_third R d).ne; rw [← h2, ← h, h1] at this; exact this rfl

theorem Tri.face_mem_facesIn (t : Tri H R) {X : Set V} (d : H.Dart) :
    R.face d ∈ facesIn R X ↔ d ∈ dartsIn R X := by
  constructor
  · rintro ⟨-, h⟩
    refine ⟨h _ (mem_face_self R d), ?_, ?_⟩
    · have := h _ (mem_face_along R d); rwa [along_fst] at this
    · have := h (R.along (R.along d)) ⟨2, rfl⟩; rwa [along_fst] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨d, rfl⟩, ?_⟩
    rw [t.face_eq]
    rintro e (rfl | rfl | rfl)
    · exact h1
    · rwa [along_fst]
    · rwa [along_fst]

theorem Tri.three_facesIn [Finite V] (t : Tri H R) (X : Set V) :
    3 * (facesIn R X).ncard ≤ (dartsIn R X).ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card (facesIn R X) (Set.toFinite _),
    Set.ncard_eq_toFinset_card (dartsIn R X) (Set.toFinite _)]
  have hmem := t.face_mem_facesIn (X := X)
  refine Finset.mul_card_image_le_card_of_maps_to (f := R.face) ?_ 3 ?_
  · intro d hd
    simp only [Set.Finite.mem_toFinset, Finset.mem_coe] at hd ⊢
    exact (hmem d).2 hd
  · intro f hf
    simp only [Set.Finite.mem_toFinset] at hf
    obtain ⟨d, rfl⟩ := hf.1
    rw [← t.face_three d, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    refine Finset.card_le_card ?_
    intro e he
    simp only [Set.Finite.mem_toFinset] at he
    have := t.face_of_mem he
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨(hmem e).1 (this ▸ hf), this⟩

/-- Each pair of a side and a neighbor of it gives a directed edge inside `X` or a lonely vertex. -/
theorem Tri.sum_nbr_le [Finite V] (t : Tri H R) (X : Set V) (𝒦 : Finset (Set V))
    (h𝒦 : ∀ K ∈ 𝒦, IsSide H X K) :
    ∑ K ∈ 𝒦, (nbr H K).ncard ≤ (dartsOut R X).ncard + (lonely H X).ncard := by
  classical
  have e1 : ∑ K ∈ 𝒦, (nbr H K).ncard =
      (𝒦.sigma fun K => (Set.toFinite (nbr H K)).toFinset).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun K _ => Set.ncard_eq_toFinset_card _ _
  rw [e1, Set.ncard_eq_toFinset_card (dartsOut R X) (Set.toFinite _),
    Set.ncard_eq_toFinset_card (lonely H X) (Set.toFinite _), ← Finset.card_disjSum]
  refine Finset.card_le_card_of_forall_subsingleton
    (fun p b => Sum.elim (fun d : H.Dart => d.fst = p.2 ∧ (R.along d).snd ∈ p.1)
      (fun y : V => y = p.2 ∧ ∀ z, H.Adj p.2 z → z ∈ p.1) b) ?_ ?_
  · rintro ⟨K, x⟩ hp
    simp only [Finset.mem_sigma, Set.Finite.mem_toFinset] at hp
    obtain ⟨hK, hx⟩ := hp
    have hK := h𝒦 K hK
    have hxX := nbr_subset hK hx
    rcases t.around hK hx with h | ⟨d, h1, h2, h3⟩
    · refine ⟨Sum.inr x, ?_, rfl, h⟩
      simp only [Finset.inr_mem_disjSum, Set.Finite.mem_toFinset]
      exact ⟨hxX, fun y hy ha => side_notMem hK (h y ha) hy⟩
    · refine ⟨Sum.inl d, ?_, h1, h3⟩
      simp only [Finset.inl_mem_disjSum, Set.Finite.mem_toFinset]
      exact ⟨h1 ▸ hxX, h2, side_notMem hK h3⟩
  · rintro (d | y) - ⟨K, x⟩ ⟨hp, hr⟩ ⟨K', x'⟩ ⟨hp', hr'⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, Set.Finite.mem_toFinset, Sum.elim_inl] at *
      obtain rfl := hr.1.symm.trans hr'.1
      rw [side_eq (h𝒦 K hp.1) (h𝒦 K' hp'.1) hr.2 hr'.2]
    · simp only [Finset.mem_coe, Finset.mem_sigma, Set.Finite.mem_toFinset, Sum.elim_inr] at *
      obtain rfl := hr.1.symm.trans hr'.1
      obtain ⟨-, u, hu, hux⟩ := hp.2
      rw [side_eq (h𝒦 K hp.1) (h𝒦 K' hp'.1) hu (hr'.2 u hux.symm)]

/-- Euler's formula for the edges inside `X`. -/
theorem Tri.euler_inner [Finite V] (t : Tri H R) (X : Set V) :
    Nat.card (fromEdgeSet (inner H X)).ConnectedComponent + (inner H X).ncard + 1 =
      Nat.card V + (facesIn R X).ncard + {K | IsSide H X K}.ncard := by
  rw [t.euler _ (show inner H X ⊆ H.edgeSet from fun e he => he.1), t.dual_card, add_assoc]

/-- The main inequality for the edges. -/
theorem Tri.inner_ge [Finite V] (t : Tri H R) (X : Set V) (𝒦 : Finset (Set V))
    (h𝒦 : ∀ K ∈ 𝒦, IsSide H X K) :
    ∑ K ∈ 𝒦, (nbr H K).ncard + 3 * (facesIn R X).ncard ≤
      2 * (inner H X).ncard + (lonely H X).ncard := by
  have h1 := t.sum_nbr_le X 𝒦 h𝒦
  have h2 := t.three_facesIn X
  have h3 := darts_le (R := R) X
  omega

end PlaneGraph.PlanarProof
