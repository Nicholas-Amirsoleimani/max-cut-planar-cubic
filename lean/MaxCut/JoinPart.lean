module

public import MaxCut.JoinCut
public import MaxCut.JoinOcc
public import Mathlib.Data.Fintype.Powerset

/-! # Joins in triangulations: the best partition (Lemma 2.3 of the paper) -/

@[expose] public section

namespace PlaneGraph.JoinProof
variable {V : Type*} {H : SimpleGraph V}

theorem part_eq {P : Finset (Set V)} (hP : IsPart P) {X Y : Set V} (hX : X ∈ P) (hY : Y ∈ P)
    {v : V} (h1 : v ∈ X) (h2 : v ∈ Y) : X = Y :=
  (hP.2 v).unique ⟨hX, h1⟩ ⟨hY, h2⟩

theorem part_ne {P : Finset (Set V)} (hP : IsPart P) {X : Set V} (hX : X ∈ P) : X.Nonempty := by
  rw [← Set.ne_empty_iff_nonempty]
  rintro rfl
  exact hP.1 hX

/-- Replace a class by two pieces. -/
theorem refine_part {P : Finset (Set V)} (hP : IsPart P) {Y A B : Set V} (hY : Y ∈ P)
    (hu : A ∪ B = Y) (hd : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty) (f : Set V → ℕ) :
    ∃ Q, IsPart Q ∧ Q.card = P.card + 1 ∧ ∑ X ∈ Q, f X + f Y = ∑ X ∈ P, f X + (f A + f B) := by
  classical
  have hAY : A ⊆ Y := hu ▸ Set.subset_union_left
  have hBY : B ⊆ Y := hu ▸ Set.subset_union_right
  have hAB : A ≠ B := by
    rintro rfl
    obtain ⟨a, ha⟩ := hA
    exact Set.disjoint_left.1 hd ha ha
  have hB' : B ∉ P.erase Y := by
    intro h
    obtain ⟨b, hb⟩ := hB
    exact (Finset.mem_erase.1 h).1 (part_eq hP (Finset.mem_erase.1 h).2 hY hb (hBY hb))
  have hA' : A ∉ insert B (P.erase Y) := by
    intro h
    rcases Finset.mem_insert.1 h with h | h
    · exact hAB h
    · obtain ⟨a, ha⟩ := hA
      exact (Finset.mem_erase.1 h).1 (part_eq hP (Finset.mem_erase.1 h).2 hY ha (hAY ha))
  refine ⟨insert A (insert B (P.erase Y)), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h
    rcases Finset.mem_insert.1 h with h | h
    · exact hA.ne_empty h.symm
    rcases Finset.mem_insert.1 h with h | h
    · exact hB.ne_empty h.symm
    · exact hP.1 (Finset.mem_erase.1 h).2
  · intro v
    by_cases hv : v ∈ Y
    · have hv' := hv
      rw [← hu] at hv'
      rcases hv' with hvA | hvB
      · refine ⟨A, ⟨Finset.mem_insert_self _ _, hvA⟩, ?_⟩
        rintro Z ⟨hZ, hvZ⟩
        rcases Finset.mem_insert.1 hZ with h | h
        · exact h
        rcases Finset.mem_insert.1 h with h | h
        · subst h
          exact absurd hvZ (Set.disjoint_left.1 hd hvA)
        · exact absurd (part_eq hP (Finset.mem_erase.1 h).2 hY hvZ hv) (Finset.mem_erase.1 h).1
      · refine ⟨B, ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hvB⟩, ?_⟩
        rintro Z ⟨hZ, hvZ⟩
        rcases Finset.mem_insert.1 hZ with h | h
        · subst h
          exact absurd hvB (Set.disjoint_left.1 hd hvZ)
        rcases Finset.mem_insert.1 h with h | h
        · exact h
        · exact absurd (part_eq hP (Finset.mem_erase.1 h).2 hY hvZ hv) (Finset.mem_erase.1 h).1
    · obtain ⟨X, ⟨hX, hvX⟩, huniq⟩ := hP.2 v
      have hXY : X ≠ Y := by rintro rfl; exact hv hvX
      refine ⟨X, ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_erase.2 ⟨hXY, hX⟩)), hvX⟩, ?_⟩
      rintro Z ⟨hZ, hvZ⟩
      rcases Finset.mem_insert.1 hZ with h | h
      · subst h
        exact absurd (hAY hvZ) hv
      rcases Finset.mem_insert.1 h with h | h
      · subst h
        exact absurd (hBY hvZ) hv
      · exact huniq Z ⟨(Finset.mem_erase.1 h).2, hvZ⟩
  · rw [Finset.card_insert_of_notMem hA', Finset.card_insert_of_notMem hB',
      Finset.card_erase_of_mem hY]
    have := Finset.card_pos.2 ⟨Y, hY⟩
    omega
  · rw [Finset.sum_insert hA', Finset.sum_insert hB', ← Finset.add_sum_erase P f hY]
    omega

/-- A partition with the largest sum, and among these with the largest number of classes. -/
structure Opt (H : SimpleGraph V) (T : Set V) (P : Finset (Set V)) : Prop where
  part : IsPart P
  max : ∀ Q, IsPart Q → ∑ X ∈ Q, oddComps H T X ≤ ∑ X ∈ P, oddComps H T X
  card : ∀ Q, IsPart Q → ∑ X ∈ Q, oddComps H T X = ∑ X ∈ P, oddComps H T X → Q.card ≤ P.card

variable [Finite V] {R : Rotation H} {T : Set V}

theorem exists_opt (H : SimpleGraph V) (T : Set V) {P₀ : Finset (Set V)} (h₀ : IsPart P₀) :
    ∃ P, Opt H T P := by
  have : Finite (Finset (Set V)) := by
    have := Fintype.ofFinite (Set V)
    infer_instance
  obtain ⟨P₁, h₁, m₁⟩ := Set.exists_max_image {P : Finset (Set V) | IsPart P}
    (fun P => ∑ X ∈ P, oddComps H T X) (Set.toFinite _) ⟨P₀, h₀⟩
  obtain ⟨P₂, h₂, m₂⟩ := Set.exists_max_image {P : Finset (Set V) | IsPart P ∧
    ∑ X ∈ P, oddComps H T X = ∑ X ∈ P₁, oddComps H T X}
    (fun P => P.card) (Set.toFinite _) ⟨P₁, h₁, rfl⟩
  exact ⟨P₂, h₂.1, fun Q hQ => h₂.2 ▸ m₁ Q hQ, fun Q hQ hs => m₂ Q ⟨hQ, hs.trans h₂.2⟩⟩

/-- The neighbors of a direction of a big class form a separating triangle. -/
theorem dir_sep (hH : IsTriangulation H R) {X K : Set V} (hc : 4 ≤ cc H T X)
    (hK : Dir H T X K) :
    IsSeparatingTriangle H (nbr H K) ∧ IsSide H (nbr H K) K ∧
      IsSide H (nbr H K) (K ∪ nbr H K)ᶜ ∧ nbr H (K ∪ nbr H K)ᶜ = nbr H K := by
  refine sep_of_three hH (side_nonempty hK.1) (side_cn hK.1) hK.2.2 ?_
  obtain ⟨L, hL, hLK⟩ := Set.exists_ne_of_one_lt_ncard (s := {K | Dir H T X K})
    (by rw [cc] at hc; omega) K
  obtain ⟨v, hv⟩ := side_nonempty hL.1
  refine ⟨v, ?_⟩
  rintro (h | h)
  · exact hLK (side_eq hL.1 hK.1 ⟨v, hv, h⟩)
  · exact Set.disjoint_left.1 (side_disjoint hL.1) hv (side_nbr hK.1 h)

/-- Lemma 2.3 of the paper. -/
theorem nocut (hH : IsTriangulation H R) (hT : Even T.ncard) {P : Finset (Set V)}
    (hP : Opt H T P) {X K Y : Set V} (hX : X ∈ P) (hc : 4 ≤ cc H T X) (hK : Dir H T X K)
    (hY : Y ∈ P) (hXY : X ≠ Y) : Y ⊆ K ∨ Disjoint Y (K ∪ nbr H K) := by
  obtain ⟨hs, h1, h2, h3⟩ := dir_sep hH hc hK
  have hYS : Disjoint Y (nbr H K) := by
    rw [Set.disjoint_left]
    intro v hv hvS
    exact hXY (part_eq hP.part hX hY (side_nbr hK.1 hvS) hv)
  by_contra hcon
  rw [not_or, Set.not_subset, Set.not_disjoint_iff] at hcon
  obtain ⟨⟨b, hbY, hbK⟩, a, haY, haK⟩ := hcon
  have haS := Set.disjoint_left.1 hYS haY
  have hbS := Set.disjoint_left.1 hYS hbY
  have haK' : a ∈ K := haK.resolve_right haS
  have hdKS : Disjoint K (nbr H K) := side_disjoint h1
  have hd : Disjoint K (K ∪ nbr H K)ᶜ := by
    rw [Set.disjoint_left]; intro v hv hv'; exact hv' (Or.inl hv)
  have hcut : Cut H (nbr H K) K (K ∪ nbr H K)ᶜ Y :=
    { side := h1
      side' := h2
      union := by
        ext v
        have : v ∈ K → v ∉ nbr H K := fun hv => Set.disjoint_left.1 hdKS hv
        simp only [Set.mem_union, Set.mem_compl_iff]
        tauto
      disj := hd
      cn := cn_of_clique hs.2.1
      nb := rfl
      nb' := h3
      avoid := hYS
      ne := by
        rw [← Set.ncard_pos (Set.toFinite _), hK.2.2]; omega }
  have hu : Y ∩ K ∪ Y ∩ (K ∪ nbr H K)ᶜ = Y := by
    rw [← Set.inter_union_distrib_left, hcut.union, Set.inter_eq_left]
    intro v hv
    exact Set.disjoint_left.1 hYS hv
  obtain ⟨Q, hQ, hQc, hQs⟩ := refine_part hP.part hY hu
    (hd.mono Set.inter_subset_right Set.inter_subset_right) ⟨a, haY, haK'⟩
    ⟨b, hbY, fun h => h.elim hbK hbS⟩ (oddComps H T)
  have h4 := hcut.split hT
  have h5 := hP.max Q hQ
  have h6 := hP.card Q hQ (by omega)
  omega

open Classical in
/-- The big classes. -/
noncomputable def big (H : SimpleGraph V) (T : Set V) (P : Finset (Set V)) : Finset (Set V) :=
  P.filter fun X => 4 ≤ cc H T X

theorem mem_big {P : Finset (Set V)} {X : Set V} : X ∈ big H T P ↔ X ∈ P ∧ 4 ≤ cc H T X := by
  classical
  exact Finset.mem_filter

theorem laminar (hH : IsTriangulation H R) (hT : Even T.ncard) {P : Finset (Set V)}
    (hP : Opt H T P) : Laminar (big H T P) (Dir H T) where
  ne X hX := part_ne hP.part (mem_big.1 hX).1
  disj X _ K hK := side_disjoint hK.1
  eq X _ K K' hK hK' hm := side_eq hK.1 hK'.1 hm
  up X hX Y hY hXY K L hK hL hYK hm := by
    rw [mem_big] at hX hY
    have h1 := (nocut hH hT hP hX.1 hX.2 hK hY.1 hXY).resolve_left hYK
    have h2 : K ∪ nbr H K ⊆ L := (side_cn hK.1).union_nbr.subset_side hL.1 h1.symm
      (hm.mono (Set.inter_subset_inter_left _ Set.subset_union_left))
    have h3 : (nbr H K).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _), hK.2.2]; omega
    obtain ⟨v, hv⟩ := h3
    refine (nocut hH hT hP hY.1 hY.2 hL hX.1 hXY.symm).resolve_right fun h => ?_
    exact Set.disjoint_left.1 h (side_nbr hK.1 hv) (Or.inl (h2 (Or.inr hv)))
  down X hX Y hY hXY K L hK hL hYK hXL := by
    rw [mem_big] at hX hY
    have h1 := (nocut hH hT hP hY.1 hY.2 hL hX.1 hXY.symm).resolve_left hXL
    have h3 : (nbr H L).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _), hL.2.2]; omega
    obtain ⟨v, hv⟩ := h3
    exact Set.subset_union_left.trans ((side_cn hL.1).union_nbr.subset_side hK.1 h1.symm
      ⟨v, Or.inr hv, hYK (side_nbr hL.1 hv)⟩)

end PlaneGraph.JoinProof
