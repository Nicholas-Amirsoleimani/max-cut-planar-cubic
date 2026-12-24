module

public import MaxCut.PlanarCount

/-! # Planar part, 4: the results, proved from the assumptions collected in `Tri` -/

@[expose] public section

namespace PlaneGraph.PlanarProof
open SimpleGraph
variable {V : Type*} [Finite V] {H : SimpleGraph V} {R : Rotation H}

theorem connected_iff (H : SimpleGraph V) (S : Set V) :
    (H.induce Sᶜ).Connected ↔ {K | IsSide H S K}.ncard = 1 := by
  rw [ncard_sides, card_connectedComponent_eq_one_iff]

theorem one_le_sides (H : SimpleGraph V) {S : Set V} (h : S.ncard < Nat.card V) :
    1 ≤ {K | IsSide H S K}.ncard := by
  have : S ≠ Set.univ := by rintro rfl; rw [Set.ncard_univ] at h; omega
  obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem S).1 this
  obtain ⟨K, hK, -⟩ := side_exists (H := H) hv
  exact (Set.ncard_pos).2 ⟨K, hK⟩

/-- If all edges inside `S` have an end `z`, then the complement of `S` is connected. -/
theorem Tri.star (t : Tri H R) {S : Set V} (z : V)
    (hz : ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → u = z ∨ v = z) :
    (facesIn R S).ncard + {K | IsSide H S K}.ncard ≤ 1 := by
  have h1 := t.euler_inner S
  have h2 := card_comps_le (fromEdgeSet (inner H S)) {v | v ∈ S ∧ H.Adj v z ∧ z ∈ S} (by
    rintro v ⟨hv, ha, hzS⟩
    exact ⟨z, fun h => h.2.1.ne rfl, (inner_adj.2 ⟨ha, hv, hzS⟩).reachable⟩)
  have h3 : (inner H S).ncard ≤ {v | v ∈ S ∧ H.Adj v z ∧ z ∈ S}.ncard := by
    refine (Set.ncard_le_ncard ?_).trans (Set.ncard_image_le (f := fun v => s(v, z)))
    intro e
    induction e with
    | _ u v =>
      rintro ⟨ha, hS⟩
      have ha : H.Adj u v := ha
      have hu := hS u (by simp)
      have hv := hS v (by simp)
      rcases hz u hu v hv ha with rfl | rfl
      · exact ⟨v, ⟨hv, ha.symm, hu⟩, Sym2.eq_swap⟩
      · exact ⟨u, ⟨hu, ha, hv⟩, rfl⟩
  omega

theorem Tri.threeConnected (t : Tri H R) : ThreeConnected H := by
  have h4 := t.four
  refine ⟨h4, fun S hS _ => ?_⟩
  rw [connected_iff]
  have h1 := one_le_sides H (S := S) (by omega)
  have : Nonempty V := t.connected.nonempty
  have hz : ∃ z, ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → u = z ∨ v = z := by
    interval_cases h : S.ncard
    · rw [Set.ncard_eq_zero] at h
      subst h
      exact ⟨Classical.arbitrary V, fun u hu => absurd hu (Set.notMem_empty u)⟩
    · obtain ⟨a, rfl⟩ := Set.ncard_eq_one.1 h
      exact ⟨a, fun u hu v _ _ => Or.inl hu⟩
    · obtain ⟨a, b, -, rfl⟩ := Set.ncard_eq_two.1 h
      refine ⟨a, ?_⟩
      rintro u (rfl | rfl) v (rfl | rfl) ha
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl ha.ne
  obtain ⟨z, hz⟩ := hz
  have := t.star z hz
  omega

theorem Tri.three_le_nbr (t : Tri H R) {X K : Set V} (hX : 3 ≤ X.ncard) (hK : IsSide H X K) :
    3 ≤ (nbr H K).ncard := by
  by_contra hlt
  have hc := t.threeConnected.2 (nbr H K) (by omega) (Set.toFinite _)
  obtain ⟨x, hx, hxn⟩ : ∃ x ∈ X, x ∉ nbr H K := by
    by_contra hcon
    push Not at hcon
    have := Set.ncard_le_ncard hcon
    omega
  obtain ⟨u, hu⟩ := side_nonempty hK
  have hr := hc.preconnected ⟨u, fun h => h.1 hu⟩ ⟨x, hxn⟩
  refine side_notMem hK (?_ : x ∈ K) hx
  refine reachable_closed (P := fun w : ↥(nbr H K)ᶜ => w.1 ∈ K) ?_ hr hu
  intro a b hab ha
  by_contra hb
  exact b.2 ⟨hb, a.1, ha, by simpa using hab⟩

/-- A triangle: exactly two components of the dual graph. -/
theorem Tri.two (t : Tri H R) {S : Set V} (hS : S.ncard = 3)
    (ha : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → H.Adj x y) :
    (facesIn R S).ncard + {K | IsSide H S K}.ncard = 2 := by
  have h1 := t.euler_inner S
  have h2 := comps_inner (H := H) (X := S) (by omega)
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.ncard_eq_three.1 hS
  have axy := ha x (by simp) y (by simp) hxy
  have axz := ha x (by simp) z (by simp) hxz
  have ayz := ha y (by simp) z (by simp) hyz
  have h3 := card_comps_le (fromEdgeSet (inner H {x, y, z})) {x, y} (by
    rintro v (rfl | rfl)
    · exact ⟨z, by simp [hxz.symm, hyz.symm],
        (inner_adj.2 ⟨axz, by simp, by simp⟩).reachable⟩
    · exact ⟨z, by simp [hxz.symm, hyz.symm],
        (inner_adj.2 ⟨ayz, by simp, by simp⟩).reachable⟩)
  rw [Set.ncard_pair hxy] at h3
  have h4 : inner H {x, y, z} = {s(x, y), s(x, z), s(y, z)} := by
    ext e
    induction e with
    | _ u v =>
      constructor
      · rintro ⟨hadj, hm⟩
        have hadj : H.Adj u v := hadj
        have hu := hm u (by simp)
        have hv := hm v (by simp)
        have hne := hadj.ne
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp_all
      · rintro (h | h | h) <;> rw [h]
        · exact ⟨axy, by simp⟩
        · exact ⟨axz, by simp⟩
        · exact ⟨ayz, by simp⟩
  have h5 : (inner H {x, y, z}).ncard = 3 := by
    rw [h4, Set.ncard_eq_three]
    refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;> simp [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
  omega

theorem Tri.sides (t : Tri H R) {S : Set V} (hS : S.ncard = 3) (hn : ¬ (H.induce Sᶜ).Connected) :
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → H.Adj x y) ∧
    ∃ K K', Disjoint K K' ∧ K ∪ K' = Sᶜ ∧ K.Nonempty ∧ K'.Nonempty ∧
      (∀ L, IsSide H S L ↔ L = K ∨ L = K') ∧ nbr H K = S ∧ nbr H K' = S := by
  have h4 := t.four
  have h1 := one_le_sides H (S := S) (by omega)
  rw [connected_iff] at hn
  have ha : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → H.Adj x y := by
    intro x hx y hy hxy
    by_contra hadj
    have hc : (S \ {x, y}).ncard = 1 := by
      rw [Set.ncard_sdiff (by rintro v (rfl | rfl) <;> assumption), Set.ncard_pair hxy, hS]
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.1 hc
    have hm : ∀ u ∈ S, u = x ∨ u = y ∨ u = z := by
      intro u hu
      by_cases h : u ∈ ({x, y} : Set V)
      · rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · have : u ∈ S \ {x, y} := ⟨hu, h⟩
        rw [hz] at this
        exact Or.inr (Or.inr this)
    have := t.star (S := S) z (by
      intro u hu v hv huv
      rcases hm u hu with rfl | rfl | rfl
      · rcases hm v hv with rfl | rfl | rfl
        · exact absurd rfl huv.ne
        · exact absurd huv hadj
        · exact Or.inr rfl
      · rcases hm v hv with rfl | rfl | rfl
        · exact absurd huv.symm hadj
        · exact absurd rfl huv.ne
        · exact Or.inr rfl
      · exact Or.inl rfl)
    omega
  refine ⟨ha, ?_⟩
  have h2 := t.two hS ha
  obtain ⟨K, K', hne, hKK⟩ := Set.ncard_eq_two.1 (show {K | IsSide H S K}.ncard = 2 by omega)
  have hiff : ∀ L, IsSide H S L ↔ L = K ∨ L = K' := fun L => by
    have := Set.ext_iff.1 hKK L
    simpa using this
  have hK : IsSide H S K := (hiff K).2 (Or.inl rfl)
  have hK' : IsSide H S K' := (hiff K').2 (Or.inr rfl)
  have hnbr : ∀ L, IsSide H S L → nbr H L = S := fun L hL =>
    Set.eq_of_subset_of_ncard_le (nbr_subset hL) (hS ▸ t.three_le_nbr hS.ge hL)
  refine ⟨K, K', ?_, ?_, side_nonempty hK, side_nonempty hK', hiff, hnbr K hK, hnbr K' hK'⟩
  · exact Set.disjoint_left.2 fun v hv hv' => hne (side_eq hK hK' hv hv')
  · ext v
    constructor
    · rintro (hv | hv)
      · exact side_notMem hK hv
      · exact side_notMem hK' hv
    · intro hv
      obtain ⟨L, hL, hvL⟩ := side_exists (H := H) hv
      rcases (hiff L).1 hL with rfl | rfl
      · exact Or.inl hvL
      · exact Or.inr hvL

theorem Tri.triangle_face (t : Tri H R) {S : Set V} (hS : S.ncard = 3)
    (ha : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → H.Adj x y) :
    (H.induce Sᶜ).Connected ↔ ∃ d : H.Dart, S = {d.fst, d.snd, (R.along d).snd} := by
  have h4 := t.four
  have h1 := one_le_sides H (S := S) (by omega)
  have h2 := t.two hS ha
  have h3 : ∀ d : H.Dart, ({d.fst, d.snd, (R.along d).snd} : Set V).ncard = 3 := fun d =>
    Set.ncard_eq_three.2 ⟨_, _, _, d.adj.ne, (t.adj_third' d).ne.symm, (adj_third R d).ne, rfl⟩
  rw [connected_iff]
  constructor
  · intro h
    obtain ⟨f, hf⟩ := (Set.ncard_pos).1 (show 0 < (facesIn R S).ncard by omega)
    obtain ⟨d, rfl⟩ := hf.1
    obtain ⟨hd1, hd2, hd3⟩ := (t.face_mem_facesIn d).1 hf
    refine ⟨d, (Set.eq_of_subset_of_ncard_le ?_ (by rw [hS, h3])).symm⟩
    rintro v (rfl | rfl | rfl) <;> assumption
  · rintro ⟨d, hd⟩
    have hf : R.face d ∈ facesIn R S := (t.face_mem_facesIn d).2 (by
      rw [hd]; exact ⟨by simp, by simp, by simp⟩)
    have := (Set.ncard_pos).2 ⟨_, hf⟩
    omega

theorem Tri.edges_le (t : Tri H R) {Y : Set V} (hY : 3 ≤ Y.ncard) :
    (inner H Y).ncard + 6 ≤ 3 * Y.ncard := by
  have h1 := t.euler_inner Y
  have h2 := comps_inner (H := H) (X := Y) (by omega)
  have h3 := t.inner_ge Y (Set.toFinite {K | IsSide H Y K}).toFinset (by simp)
  have h4 : 3 * {K | IsSide H Y K}.ncard ≤
      ∑ K ∈ (Set.toFinite {K | IsSide H Y K}).toFinset, (nbr H K).ncard := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _), mul_comm, ← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun K hK => t.three_le_nbr hY (by simpa using hK)
  omega

theorem Tri.count (t : Tri H R) {X : Set V} (hX : 3 ≤ X.ncard) {𝒦 : Set (Set V)}
    (h𝒦 : ∀ K ∈ 𝒦, IsSide H X K) :
    2 * 𝒦.ncard + 4 ≤ 2 * X.ncard + {K ∈ 𝒦 | (nbr H K).ncard = 3}.ncard := by
  classical
  have h1 := t.euler_inner X
  have h2 := comps_inner (H := H) (X := X) (by omega)
  have h3 := t.inner_ge X (Set.toFinite {K | IsSide H X K}).toFinset (by simp)
  have h4 : 4 * {K | IsSide H X K}.ncard ≤
      ∑ K ∈ (Set.toFinite {K | IsSide H X K}).toFinset, (nbr H K).ncard +
        {K | IsSide H X K ∧ (nbr H K).ncard = 3}.ncard := by
    have e : {K | IsSide H X K ∧ (nbr H K).ncard = 3}.ncard =
        ∑ K ∈ (Set.toFinite {K | IsSide H X K}).toFinset,
          if (nbr H K).ncard = 3 then 1 else 0 := by
      rw [← Finset.card_filter, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      congr 1
      ext K
      simp
    rw [e, ← Finset.sum_add_distrib, Set.ncard_eq_toFinset_card _ (Set.toFinite _), mul_comm,
      ← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun K hK => ?_
    have := t.three_le_nbr hX (K := K) (by simpa using hK)
    split_ifs <;> omega
  have hsub : 𝒦 ⊆ {K | IsSide H X K} := h𝒦
  have h5 : {K | IsSide H X K ∧ (nbr H K).ncard = 3}.ncard ≤
      {K ∈ 𝒦 | (nbr H K).ncard = 3}.ncard + ({K | IsSide H X K} \ 𝒦).ncard := by
    refine (Set.ncard_le_ncard ?_).trans (Set.ncard_union_le _ _)
    rintro K ⟨hK, h⟩
    by_cases hm : K ∈ 𝒦
    · exact Or.inl ⟨hm, h⟩
    · exact Or.inr ⟨hK, hm⟩
  have h6 := Set.ncard_sdiff_add_ncard_of_subset hsub
  omega

end PlaneGraph.PlanarProof
