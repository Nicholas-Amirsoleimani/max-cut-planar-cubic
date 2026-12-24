module

public import MaxCut.Interface1

/-! # Joins in triangulations: components of `H - X`, described with sets only -/

@[expose] public section

namespace PlaneGraph.JoinProof
variable {V : Type*} {H : SimpleGraph V}

/-- `C` is connected, said without walks. -/
def Cn (H : SimpleGraph V) (C : Set V) : Prop :=
  ∀ A ⊆ C, A.Nonempty → (∀ u ∈ A, ∀ v ∈ C, H.Adj u v → v ∈ A) → A = C

theorem reach_closed {X A : Set V} (hA : ∀ u ∈ A, ∀ v, v ∉ X → H.Adj u v → v ∈ A)
    {a b : ↥Xᶜ} (h : (H.induce Xᶜ).Reachable a b) (ha : a.1 ∈ A) : b.1 ∈ A := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact ha
  | @cons u v w h p ih => exact ih (hA u.1 ha v.1 v.2 h)

theorem mem_side {X : Set V} {a : ↥Xᶜ} {w : V} :
    w ∈ (Subtype.val '' ((H.induce Xᶜ).connectedComponentMk a).supp : Set V) ↔
      ∃ hw : w ∈ Xᶜ, (H.induce Xᶜ).Reachable a ⟨w, hw⟩ := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine ⟨b.2, ?_⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hb
    exact hb.symm
  · rintro ⟨hw, h⟩
    refine ⟨⟨w, hw⟩, ?_, rfl⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact h.symm

theorem exists_side {X : Set V} {v : V} (hv : v ∉ X) : ∃ K, IsSide H X K ∧ v ∈ K :=
  ⟨_, ⟨(H.induce Xᶜ).connectedComponentMk ⟨v, hv⟩, rfl⟩,
    mem_side.2 ⟨hv, SimpleGraph.Reachable.refl _⟩⟩

theorem isSide_iff {X K : Set V} :
    IsSide H X K ↔ K.Nonempty ∧ Disjoint K X ∧ nbr H K ⊆ X ∧ Cn H K := by
  constructor
  · rintro ⟨c, rfl⟩
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ a =>
    have step : ∀ u ∈ (Subtype.val '' ((H.induce Xᶜ).connectedComponentMk a).supp : Set V),
        ∀ v, v ∉ X → H.Adj u v →
          v ∈ (Subtype.val '' ((H.induce Xᶜ).connectedComponentMk a).supp : Set V) := by
      intro u hu v hv huv
      obtain ⟨hu', hr⟩ := mem_side.1 hu
      have huv' : (H.induce Xᶜ).Adj ⟨u, hu'⟩ ⟨v, hv⟩ := huv
      exact mem_side.2 ⟨hv, hr.trans huv'.reachable⟩
    refine ⟨⟨a, mem_side.2 ⟨a.2, SimpleGraph.Reachable.refl _⟩⟩, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro w hw
      exact (mem_side.1 hw).1
    · rintro v ⟨hv, u, hu, huv⟩
      by_contra hvX
      exact hv (step u hu v hvX huv)
    · intro A hAK ⟨b, hb⟩ hA
      refine Set.Subset.antisymm hAK ?_
      intro w hw
      obtain ⟨hb', hrb⟩ := mem_side.1 (hAK hb)
      obtain ⟨hw', hrw⟩ := mem_side.1 hw
      exact reach_closed (A := A) (fun u hu v hv huv => hA u hu v (step u (hAK hu) v hv huv) huv)
        (hrb.symm.trans hrw) hb
  · rintro ⟨⟨v, hv⟩, hd, hn, hc⟩
    have hvX : v ∉ X := Set.disjoint_left.1 hd hv
    refine ⟨(H.induce Xᶜ).connectedComponentMk ⟨v, hvX⟩, ?_⟩
    refine Set.Subset.antisymm ?_ ?_
    · rw [← Set.inter_eq_left]
      refine hc _ Set.inter_subset_left
        ⟨v, hv, mem_side.2 ⟨hvX, SimpleGraph.Reachable.refl _⟩⟩ ?_
      rintro u ⟨hu, hu'⟩ w hw huw
      refine ⟨hw, ?_⟩
      obtain ⟨hu'', hr⟩ := mem_side.1 hu'
      have hwX : w ∉ X := Set.disjoint_left.1 hd hw
      have huw' : (H.induce Xᶜ).Adj ⟨u, hu''⟩ ⟨w, hwX⟩ := huw
      exact mem_side.2 ⟨hwX, hr.trans huw'.reachable⟩
    · intro w hw
      obtain ⟨hw', hr⟩ := mem_side.1 hw
      refine reach_closed (A := K) ?_ hr hv
      intro u hu x hx hux
      by_contra hxK
      exact hx (hn ⟨hxK, u, hu, hux⟩)

theorem side_nonempty {X K : Set V} (h : IsSide H X K) : K.Nonempty := (isSide_iff.1 h).1
theorem side_disjoint {X K : Set V} (h : IsSide H X K) : Disjoint K X := (isSide_iff.1 h).2.1
theorem side_nbr {X K : Set V} (h : IsSide H X K) : nbr H K ⊆ X := (isSide_iff.1 h).2.2.1
theorem side_cn {X K : Set V} (h : IsSide H X K) : Cn H K := (isSide_iff.1 h).2.2.2

/-- A connected set that avoids `X` and meets a component of `H - X` is contained in it. -/
theorem Cn.subset_side {X K C : Set V} (hC : Cn H C) (hK : IsSide H X K) (hd : Disjoint C X)
    (hm : (C ∩ K).Nonempty) : C ⊆ K := by
  rw [← Set.inter_eq_left]
  refine hC _ Set.inter_subset_left hm ?_
  rintro u ⟨_, hu⟩ v hv huv
  refine ⟨hv, ?_⟩
  by_contra hvK
  exact Set.disjoint_left.1 hd hv (side_nbr hK ⟨hvK, u, hu, huv⟩)

theorem side_eq {X K L : Set V} (hK : IsSide H X K) (hL : IsSide H X L)
    (hm : (K ∩ L).Nonempty) : K = L :=
  Set.Subset.antisymm ((side_cn hK).subset_side hL (side_disjoint hK) hm)
    ((side_cn hL).subset_side hK (side_disjoint hL) (by rwa [Set.inter_comm]))

theorem Cn.union {C D : Set V} (hC : Cn H C) (hD : Cn H D) {u v : V} (hu : u ∈ C) (hv : v ∈ D)
    (huv : H.Adj u v) : Cn H (C ∪ D) := by
  intro A hA hne hcl
  have h1 : (A ∩ C).Nonempty → C ⊆ A := by
    intro h
    rw [← Set.inter_eq_right]
    refine hC _ Set.inter_subset_right h ?_
    rintro x ⟨hx, _⟩ y hy hxy
    exact ⟨hcl x hx y (Or.inl hy) hxy, hy⟩
  have h2 : (A ∩ D).Nonempty → D ⊆ A := by
    intro h
    rw [← Set.inter_eq_right]
    refine hD _ Set.inter_subset_right h ?_
    rintro x ⟨hx, _⟩ y hy hxy
    exact ⟨hcl x hx y (Or.inr hy) hxy, hy⟩
  refine Set.Subset.antisymm hA ?_
  obtain ⟨a, ha⟩ := hne
  rcases hA ha with h | h
  · have hCA := h1 ⟨a, ha, h⟩
    exact Set.union_subset hCA (h2 ⟨v, hcl u (hCA hu) v (Or.inr hv) huv, hv⟩)
  · have hDA := h2 ⟨a, ha, h⟩
    exact Set.union_subset (h1 ⟨u, hcl v (hDA hv) u (Or.inl hu) huv.symm, hu⟩) hDA

theorem Cn.union_nbr {K : Set V} (hK : Cn H K) : Cn H (K ∪ nbr H K) := by
  intro A hA hne hcl
  have h1 : (A ∩ K).Nonempty → K ⊆ A := by
    intro h
    rw [← Set.inter_eq_right]
    refine hK _ Set.inter_subset_right h ?_
    rintro x ⟨hx, _⟩ y hy hxy
    exact ⟨hcl x hx y (Or.inl hy) hxy, hy⟩
  have h2 : K ⊆ A := by
    obtain ⟨a, ha⟩ := hne
    rcases hA ha with h | ⟨h, u, hu, hua⟩
    · exact h1 ⟨a, ha, h⟩
    · exact h1 ⟨u, hcl a ha u (Or.inl hu) hua.symm, hu⟩
  refine Set.Subset.antisymm hA (Set.union_subset h2 ?_)
  rintro v ⟨hv, u, hu, huv⟩
  exact hcl u (h2 hu) v (Or.inr ⟨hv, u, hu, huv⟩) huv

theorem cn_of_clique {S : Set V} (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → H.Adj x y) : Cn H S := by
  intro A hA ⟨a, ha⟩ hcl
  refine Set.Subset.antisymm hA ?_
  intro v hv
  by_cases h : a = v
  · exact h ▸ ha
  · exact hcl a ha v hv (hS a (hA ha) v hv h)

theorem side_of_connected {X K : Set V} (h : (H.induce Xᶜ).Connected) (hK : IsSide H X K) :
    K = Xᶜ := by
  obtain ⟨c, rfl⟩ := hK
  induction c using SimpleGraph.ConnectedComponent.ind with
  | _ a =>
  ext w
  exact ⟨fun hw => (mem_side.1 hw).1, fun hw => mem_side.2 ⟨hw, h.preconnected _ _⟩⟩

/-- A direction of `X`: an odd component of `H - X` with exactly three neighbors. -/
def Dir (H : SimpleGraph V) (T X K : Set V) : Prop :=
  IsSide H X K ∧ Odd (K ∩ T).ncard ∧ (nbr H K).ncard = 3

/-- `c(X)` of the paper. -/
noncomputable def cc (H : SimpleGraph V) (T X : Set V) : ℕ := {K | Dir H T X K}.ncard

variable [Finite V] {R : Rotation H}

/-- A connected set with three neighbors, such that something else is left. -/
theorem sep_of_three (hH : IsTriangulation H R) {K : Set V} (hne : K.Nonempty) (hK : Cn H K)
    (h3 : (nbr H K).ncard = 3) (ho : ((K ∪ nbr H K)ᶜ).Nonempty) :
    IsSeparatingTriangle H (nbr H K) ∧ IsSide H (nbr H K) K ∧
      IsSide H (nbr H K) (K ∪ nbr H K)ᶜ ∧ nbr H (K ∪ nbr H K)ᶜ = nbr H K := by
  have hdis : Disjoint K (nbr H K) := by
    rw [Set.disjoint_left]; intro v hv hv'; exact hv'.1 hv
  have hside : IsSide H (nbr H K) K := isSide_iff.2 ⟨hne, hdis, subset_rfl, hK⟩
  have hnc : ¬ (H.induce (nbr H K)ᶜ).Connected := by
    intro hc
    obtain ⟨v, hv⟩ := ho
    have h := side_of_connected hc hside
    have : v ∈ (nbr H K)ᶜ := fun h' => hv (Or.inr h')
    rw [← h] at this
    exact hv (Or.inl this)
  obtain ⟨hadj, K1, K2, hd, hu, -, -, hL, hn1, hn2⟩ := sides hH h3 hnc
  refine ⟨⟨h3, hadj, hnc⟩, hside, ?_⟩
  have key : (K ∪ nbr H K)ᶜ = (nbr H K)ᶜ \ K := by
    ext v; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff]; tauto
  rcases (hL K).1 hside with h | h
  · subst h
    have : (K ∪ nbr H K)ᶜ = K2 := by
      rw [key, ← hu, Set.union_sdiff_left]
      exact (hd.symm.sdiff_eq_left)
    rw [this]
    exact ⟨(hL K2).2 (Or.inr rfl), hn2⟩
  · subst h
    have : (K ∪ nbr H K)ᶜ = K1 := by
      rw [key, ← hu, Set.union_sdiff_right]
      exact (hd.sdiff_eq_left)
    rw [this]
    exact ⟨(hL K1).2 (Or.inl rfl), hn1⟩

/-- Lemma 2.2 for sets with at most two vertices. -/
theorem small (hH : IsTriangulation H R) {T : Set V} (hT : Even T.ncard) {X : Set V}
    (hne : X.Nonempty) (h2 : X.ncard ≤ 2) :
    cc H T X = 0 ∧ oddComps H T X ≤ X.ncard ∧
      (oddComps H T X = X.ncard → ∃ x ∈ T, X = {x}) := by
  have hcon := (threeConnected hH).2 X h2 (Set.toFinite _)
  have hpos : 1 ≤ X.ncard := (Set.ncard_pos (Set.toFinite _)).2 hne
  have hsub : {K | IsSide H X K ∧ Odd (K ∩ T).ncard} ⊆ {Xᶜ} := by
    rintro K ⟨hK, _⟩
    exact side_of_connected hcon hK
  have hq : oddComps H T X ≤ 1 := by
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_singleton] at this
  refine ⟨?_, hq.trans hpos, ?_⟩
  · have : {K | Dir H T X K} = ∅ := by
      ext K
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hK, _, h3⟩
      have := Set.ncard_le_ncard (side_nbr hK) (Set.toFinite _)
      omega
    rw [cc, this, Set.ncard_empty]
  · intro h
    have h1 : X.ncard = 1 := by omega
    obtain ⟨x, rfl⟩ := Set.ncard_eq_one.1 h1
    refine ⟨x, ?_, rfl⟩
    rw [h1] at h
    obtain ⟨K, hK⟩ := Set.ncard_eq_one.1 h
    have hKm : K ∈ {K | IsSide H {x} K ∧ Odd (K ∩ T).ncard} := by rw [hK]; rfl
    have hKe : K = {x}ᶜ := hsub hKm
    by_contra hx
    have : K ∩ T = T := by
      rw [hKe, Set.inter_eq_right]
      intro v hv hvx
      rw [Set.mem_singleton_iff] at hvx
      exact hx (hvx ▸ hv)
    have hodd := hKm.2
    rw [this] at hodd
    exact (Nat.not_odd_iff_even.2 hT) hodd

/-- Lemma 2.2 for sets with at least three vertices. -/
theorem large (hH : IsTriangulation H R) (T : Set V) {X : Set V} (h3 : 3 ≤ X.ncard) :
    2 * oddComps H T X + 4 ≤ 2 * X.ncard + cc H T X := by
  have h := count hH h3 (𝒦 := {K | IsSide H X K ∧ Odd (K ∩ T).ncard}) (fun K hK => hK.1)
  have he : {K ∈ {K | IsSide H X K ∧ Odd (K ∩ T).ncard} | (nbr H K).ncard = 3} =
      {K | Dir H T X K} := by
    ext K; simp only [Set.mem_ofPred_eq, Dir, and_assoc]
  rw [he] at h
  exact h

/-- Lemma 2.2(b). -/
theorem big_le (hH : IsTriangulation H R) {T : Set V} (hT : Even T.ncard) {X : Set V}
    (hne : X.Nonempty) (hc : 4 ≤ cc H T X) :
    2 * oddComps H T X + 4 ≤ 2 * X.ncard + cc H T X := by
  by_cases h : X.ncard ≤ 2
  · have := (small hH hT hne h).1; omega
  · exact large hH T (by omega)

/-- Lemma 2.2(a). -/
theorem notBig_le (hH : IsTriangulation H R) {T : Set V} (hT : Even T.ncard) {X : Set V}
    (hne : X.Nonempty) (hc : ¬ 4 ≤ cc H T X) :
    oddComps H T X ≤ X.ncard ∧ (oddComps H T X = X.ncard → ∃ x ∈ T, X = {x}) := by
  by_cases h : X.ncard ≤ 2
  · exact (small hH hT hne h).2
  · have := large hH T (X := X) (by omega)
    exact ⟨by omega, fun h => by omega⟩

end PlaneGraph.JoinProof
