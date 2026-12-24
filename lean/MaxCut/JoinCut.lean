module

public import MaxCut.JoinBasic

/-! # Joins in triangulations: cutting a class along a separating triangle (Lemma 2.3 of the paper) -/

@[expose] public section

namespace PlaneGraph.JoinProof
variable {V : Type*} {H : SimpleGraph V}

/-- The two sides `K`, `K'` of a clique `S`, and a set `Y` that avoids `S`. -/
structure Cut (H : SimpleGraph V) (S K K' Y : Set V) : Prop where
  side : IsSide H S K
  side' : IsSide H S K'
  union : K ∪ K' = Sᶜ
  disj : Disjoint K K'
  cn : Cn H S
  nb : nbr H K = S
  nb' : nbr H K' = S
  avoid : Disjoint Y S
  ne : S.Nonempty

theorem Cut.symm {S K K' Y : Set V} (h : Cut H S K K' Y) : Cut H S K' K Y :=
  ⟨h.side', h.side, by rw [Set.union_comm]; exact h.union, h.disj.symm, h.cn, h.nb', h.nb, h.avoid, h.ne⟩

/-- A component of `H - Y` that avoids `S` and meets `K` is a component of `H - Y ∩ K`. -/
theorem Cut.small {S K K' Y L : Set V} (h : Cut H S K K' Y) (hL : IsSide H Y L)
    (hLS : Disjoint L S) (hm : (L ∩ K).Nonempty) : L ⊆ K ∧ IsSide H (Y ∩ K) L := by
  have hLK : L ⊆ K := (side_cn hL).subset_side h.side hLS hm
  refine ⟨hLK, isSide_iff.2 ⟨side_nonempty hL,
    (side_disjoint hL).mono_right Set.inter_subset_left, ?_, side_cn hL⟩⟩
  intro v hv
  have hvY := side_nbr hL hv
  refine ⟨hvY, ?_⟩
  obtain ⟨-, u, hu, huv⟩ := hv
  by_contra hvK
  have : v ∈ S := h.nb ▸ (⟨hvK, u, hLK hu, huv⟩ : v ∈ nbr H K)
  exact Set.disjoint_left.1 h.avoid hvY this

/-- The component `C` of `H - Y` that contains `S` gives the component `C ∪ K'` of `H - Y ∩ K`. -/
theorem Cut.big {S K K' Y C : Set V} (h : Cut H S K K' Y) (hC : IsSide H Y C)
    (hSC : S ⊆ C) : IsSide H (Y ∩ K) (C ∪ K') := by
  obtain ⟨w, hw⟩ := side_nonempty h.side'
  have hdY : Disjoint (C ∪ K') (Y ∩ K) := by
    rw [Set.disjoint_left]
    rintro v (hv | hv) ⟨hY, hK⟩
    · exact Set.disjoint_left.1 (side_disjoint hC) hv hY
    · exact Set.disjoint_left.1 h.disj hK hv
  have hcover : ∀ v, v ∈ K ∨ v ∈ K' ∨ v ∈ S := by
    intro v
    by_cases hv : v ∈ S
    · exact Or.inr (Or.inr hv)
    · have : v ∈ K ∪ K' := by rw [h.union]; exact hv
      rcases this with h | h <;> tauto
  refine isSide_iff.2 ⟨⟨w, Or.inr hw⟩, hdY, ?_, ?_⟩
  · rintro v ⟨hv, u, hu, huv⟩
    have hvC : v ∉ C := fun h => hv (Or.inl h)
    have hvK' : v ∉ K' := fun h => hv (Or.inr h)
    have hvS : v ∉ S := fun h => hvC (hSC h)
    have hvK : v ∈ K := by rcases hcover v with h | h | h <;> tauto
    refine ⟨?_, hvK⟩
    rcases hu with hu | hu
    · exact side_nbr hC ⟨hvC, u, hu, huv⟩
    · exact absurd (h.nb' ▸ (⟨hvK', u, hu, huv⟩ : v ∈ nbr H K')) hvS
  · obtain ⟨s, hs⟩ := h.ne
    have hs' : s ∈ nbr H K' := h.nb'.symm ▸ hs
    obtain ⟨-, u, hu, hus⟩ := hs'
    exact (side_cn hC).union (side_cn h.side') (hSC hs) hu hus.symm

variable [Finite V] {T : Set V}

open Classical in
theorem Cut.half {S K K' Y C : Set V} (h : Cut H S K K' Y) (hC : IsSide H Y C)
    (hSC : S ⊆ C) :
    {L | (IsSide H Y L ∧ Odd (L ∩ T).ncard) ∧ L ⊆ K}.ncard +
      (if Odd ((C ∪ K') ∩ T).ncard then 1 else 0) ≤ oddComps H T (Y ∩ K) := by
  have hsub : {L | (IsSide H Y L ∧ Odd (L ∩ T).ncard) ∧ L ⊆ K} ⊆
      {L | IsSide H (Y ∩ K) L ∧ Odd (L ∩ T).ncard} := by
    rintro L ⟨⟨hL, ho⟩, hLK⟩
    obtain ⟨a, ha⟩ := side_nonempty hL
    refine ⟨(h.small hL ((side_disjoint h.side).mono_left hLK) ⟨a, ha, hLK ha⟩).2, ho⟩
  split_ifs with ho
  · have hn : C ∪ K' ∉ {L | (IsSide H Y L ∧ Odd (L ∩ T).ncard) ∧ L ⊆ K} := by
      rintro ⟨-, hLK⟩
      obtain ⟨w, hw⟩ := side_nonempty h.side'
      exact Set.disjoint_left.1 h.disj (hLK (Or.inr hw)) hw
    rw [← Set.ncard_insert_of_notMem hn (Set.toFinite _)]
    refine Set.ncard_le_ncard (Set.insert_subset ⟨h.big hC hSC, ho⟩ hsub) (Set.toFinite _)
  · exact Set.ncard_le_ncard hsub (Set.toFinite _)

theorem Cut.parity {S K K' Y C : Set V} (h : Cut H S K K' Y) (hT : Even T.ncard)
    (hSC : S ⊆ C) :
    Odd (C ∩ T).ncard → Odd ((C ∪ K') ∩ T).ncard ∨ Odd ((C ∪ K) ∩ T).ncard := by
  have h1 := Set.ncard_union_add_ncard_inter ((C ∪ K') ∩ T) ((C ∪ K) ∩ T)
    (Set.toFinite _) (Set.toFinite _)
  have hu : (C ∪ K') ∩ T ∪ (C ∪ K) ∩ T = T := by
    refine Set.Subset.antisymm (by rintro v (hv | hv) <;> exact hv.2) ?_
    intro v hv
    by_cases hvS : v ∈ S
    · exact Or.inl ⟨Or.inl (hSC hvS), hv⟩
    · have : v ∈ K ∪ K' := by rw [h.union]; exact hvS
      rcases this with h' | h'
      · exact Or.inr ⟨Or.inr h', hv⟩
      · exact Or.inl ⟨Or.inr h', hv⟩
  have hi : (C ∪ K') ∩ T ∩ ((C ∪ K) ∩ T) = C ∩ T := by
    ext v
    have : v ∈ K → v ∉ K' := fun hv => Set.disjoint_left.1 h.disj hv
    simp only [Set.mem_inter_iff, Set.mem_union]
    tauto
  rw [hu, hi] at h1
  intro ho
  by_contra hcon
  rw [not_or, Nat.not_odd_iff_even, Nat.not_odd_iff_even] at hcon
  have := hT.add_odd ho
  rw [h1] at this
  exact Nat.not_even_iff_odd.2 this (hcon.1.add hcon.2)

/-- Cutting a set `Y` along a separating triangle does not lower the number of odd components. -/
theorem Cut.split {S K K' Y : Set V} (h : Cut H S K K' Y) (hT : Even T.ncard) :
    oddComps H T Y ≤ oddComps H T (Y ∩ K) + oddComps H T (Y ∩ K') := by
  classical
  obtain ⟨s, hs⟩ := h.ne
  obtain ⟨C, hC, hsC⟩ := exists_side (H := H) (Set.disjoint_right.1 h.avoid hs)
  have hSC : S ⊆ C := h.cn.subset_side hC h.avoid.symm ⟨s, hs, hsC⟩
  have h1 := h.half (T := T) hC hSC
  have h2 := h.symm.half (T := T) hC hSC
  have hp := h.parity hT hSC
  have h0 : oddComps H T Y ≤ {L | (IsSide H Y L ∧ Odd (L ∩ T).ncard) ∧ L ⊆ K}.ncard +
      {L | (IsSide H Y L ∧ Odd (L ∩ T).ncard) ∧ L ⊆ K'}.ncard +
      (if Odd (C ∩ T).ncard then 1 else 0) := by
    have hsub : {L | IsSide H Y L ∧ Odd (L ∩ T).ncard} ⊆
        ({L | (IsSide H Y L ∧ Odd (L ∩ T).ncard) ∧ L ⊆ K} ∪
          {L | (IsSide H Y L ∧ Odd (L ∩ T).ncard) ∧ L ⊆ K'}) ∪
          (if Odd (C ∩ T).ncard then {C} else ∅) := by
      rintro L ⟨hL, ho⟩
      by_cases hLC : L = C
      · subst hLC
        rw [ite_eq_left ho]
        exact Or.inr rfl
      · have hLS : Disjoint L S := by
          rw [Set.disjoint_left]
          intro v hv hvS
          exact hLC (side_eq hL hC ⟨v, hv, hSC hvS⟩)
        obtain ⟨a, ha⟩ := side_nonempty hL
        have : a ∈ K ∪ K' := by rw [h.union]; exact Set.disjoint_left.1 hLS ha
        rcases this with h' | h'
        · exact Or.inl (Or.inl ⟨⟨hL, ho⟩, (h.small hL hLS ⟨a, ha, h'⟩).1⟩)
        · exact Or.inl (Or.inr ⟨⟨hL, ho⟩, (h.symm.small hL hLS ⟨a, ha, h'⟩).1⟩)
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    refine (Set.ncard_union_le _ _).trans ?_
    refine Nat.add_le_add (Set.ncard_union_le _ _) ?_
    split_ifs <;> simp
  split_ifs at h0 h1 h2 <;> first | omega | (exfalso; tauto)

end PlaneGraph.JoinProof
