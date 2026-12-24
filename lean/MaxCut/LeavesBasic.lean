module

public import MaxCut.Interface1

/-! # Leaves: sides, and Lemmas 3.1(b), 3.1(c), 3.3 of the paper -/

@[expose] public section

namespace PlaneGraph.LeavesProof

section Side
variable {V : Type*} {H : SimpleGraph V}

/-- A description of the components of `H - X` without connected components. -/
theorem isSide_iff {X K : Set V} :
    IsSide H X K ↔ K.Nonempty ∧ Disjoint K X ∧ nbr H K ⊆ X ∧
      ∀ P : Set V, (∃ u ∈ K, u ∈ P) → (∀ u ∈ K, ∀ v ∈ K, H.Adj u v → u ∈ P → v ∈ P) → K ⊆ P := by
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := c.nonempty_supp
      exact ⟨x.1, x, hx, rfl⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨x, _, rfl⟩ hx
      exact x.2 hx
    · rintro v ⟨hv, _, ⟨x, hx, rfl⟩, ha⟩
      by_contra hvX
      refine hv ⟨⟨v, hvX⟩, ?_, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
      rw [← hx, SimpleGraph.ConnectedComponent.eq]
      have : (H.induce Xᶜ).Adj ⟨v, hvX⟩ x := ha.symm
      exact this.reachable
    · rintro P ⟨_, ⟨x, hx, rfl⟩, hxP⟩ hcl _ ⟨y, hy, rfl⟩
      have key : ∀ (a b : ↥Xᶜ) (_ : (H.induce Xᶜ).Walk a b), a ∈ c.supp → a.1 ∈ P → b.1 ∈ P := by
        intro a b p
        induction p with
        | nil => exact fun _ h => h
        | @cons a d b h p ih =>
          intro ha haP
          have hd : d ∈ c.supp := by
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha ⊢
            rw [← ha, SimpleGraph.ConnectedComponent.eq]
            exact h.symm.reachable
          exact ih hd (hcl _ ⟨a, ha, rfl⟩ _ ⟨d, hd, rfl⟩ h haP)
      have hr : (H.induce Xᶜ).Reachable x y := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx hy
        rw [← SimpleGraph.ConnectedComponent.eq, hx, hy]
      obtain ⟨p⟩ := hr
      exact key x y p hx hxP
  · rintro ⟨⟨u, hu⟩, hd, hn, hP⟩
    have hX : ∀ {v}, v ∈ K → v ∈ Xᶜ := fun hv hvX => Set.disjoint_left.1 hd hv hvX
    refine ⟨(H.induce Xᶜ).connectedComponentMk ⟨u, hX hu⟩, Set.Subset.antisymm ?_ ?_⟩
    · refine hP _ ⟨u, hu, ⟨u, hX hu⟩, rfl, rfl⟩ ?_
      rintro _ hx y hy hxy ⟨x, hxc, rfl⟩
      refine ⟨⟨y, hX hy⟩, ?_, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hxc ⊢
      rw [← hxc, SimpleGraph.ConnectedComponent.eq]
      have : (H.induce Xᶜ).Adj ⟨y, hX hy⟩ x := hxy.symm
      exact this.reachable
    · rintro _ ⟨y, hy, rfl⟩
      have key : ∀ (a b : ↥Xᶜ) (_ : (H.induce Xᶜ).Walk a b), a.1 ∈ K → b.1 ∈ K := by
        intro a b p
        induction p with
        | nil => exact fun h => h
        | @cons a d b h p ih =>
          intro ha
          refine ih ?_
          by_contra hdK
          have h' : H.Adj a.1 d.1 := h
          exact d.2 (hn ⟨hdK, a.1, ha, h'⟩)
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hy
      obtain ⟨p⟩ := hy.symm
      exact key _ _ p hu

end Side

variable {V : Type*} [Finite V] {H : SimpleGraph V} {R : Rotation H} (hH : IsTriangulation H R)
include hH

/-- What is known about a leaf `A`: its triangle is `nbr H A`, and `B` is the other side. -/
theorem leaf_data {A : Set V} (hA : IsLeaf H A) :
    IsSeparatingTriangle H (nbr H A) ∧ IsSide H (nbr H A) A ∧
      ∃ B, Disjoint A B ∧ A ∪ B = (nbr H A)ᶜ ∧ IsSide H (nbr H A) B ∧ nbr H B = nbr H A ∧
        ∀ L, IsSide H (nbr H A) L ↔ L = A ∨ L = B := by
  obtain ⟨⟨S, hS, hSA⟩, _⟩ := hA
  obtain ⟨_, K, K', hd, hu, _, _, hL, hn, hn'⟩ := sides hH hS.1 hS.2.2
  rcases (hL A).1 hSA with rfl | rfl
  · rw [hn]
    exact ⟨hS, hSA, K', hd, hu, (hL _).2 (Or.inr rfl), hn', hL⟩
  · rw [hn']
    exact ⟨hS, hSA, K, hd.symm, by rw [Set.union_comm, hu], (hL _).2 (Or.inl rfl), hn,
      fun L => by rw [hL, or_comm]⟩

/-- Lemma 3.1(b) of the paper. -/
theorem sep_disjoint_leaf {A S' : Set V} (hA : IsLeaf H A) (hS' : IsSeparatingTriangle H S')
    (hne : S' ≠ nbr H A) : Disjoint S' A := by
  obtain ⟨hS, hSA, B, hAB, hU, hB, hnB, _⟩ := leaf_data hH hA
  by_contra hnd
  obtain ⟨z, hzS', hzA⟩ := Set.not_disjoint_iff.1 hnd
  have hAadj : ∀ u ∈ A, ∀ v, H.Adj u v → v ∉ B := by
    intro u hu v huv hv
    have h1 : v ∈ nbr H A := ⟨fun h => Set.disjoint_left.1 hAB h hv, u, hu, huv⟩
    have h2 : v ∈ (nbr H A)ᶜ := by rw [← hU]; exact Or.inr hv
    exact h2 h1
  -- `S'` does not meet `B`
  have hS'B : ∀ v ∈ S', v ∉ B := by
    intro v hv hvB
    by_cases hzv : z = v
    · subst hzv; exact Set.disjoint_left.1 hAB hzA hvB
    · exact hAadj z hzA v (hS'.2.1 z hzS' v hv hzv) hvB
  -- a vertex of `nbr H A` outside `S'`
  obtain ⟨x, hxS, hxS'⟩ : ∃ x ∈ nbr H A, x ∉ S' := by
    by_contra hcon
    push Not at hcon
    refine hne (Set.eq_of_subset_of_ncard_le hcon ?_ (Set.toFinite _)).symm
    rw [hS'.1, hS.1]
  obtain ⟨_, K, K', hd, hu, _, _, hL, hn, hn'⟩ := sides hH hS'.1 hS'.2.2
  -- the side of `S'` that contains `x` contains the rest of `nbr H A` and `B`; the other lies in `A`
  have main : ∀ K K' : Set V, Disjoint K K' → K ∪ K' = S'ᶜ → IsSide H S' K' → nbr H K = S' →
      nbr H K' = S' → x ∈ K → False := by
    intro K K' hd hu hK' hn hn' hxK
    have hcl : ∀ u ∈ K, ∀ v, H.Adj u v → v ∉ S' → v ∈ K := by
      intro u hu v huv hv
      by_contra hvK
      exact hv (hn ▸ ⟨hvK, u, hu, huv⟩)
    have hSK : ∀ v ∈ nbr H A, v ∉ S' → v ∈ K := by
      intro v hv hvS'
      by_cases hxv : x = v
      · exact hxv ▸ hxK
      · exact hcl x hxK v (hS.2.1 x hxS v hv hxv) hvS'
    have hBK : B ⊆ K := by
      have hx' : x ∈ nbr H B := by rw [hnB]; exact hxS
      obtain ⟨_, y, hy, hyx⟩ := hx'
      refine (isSide_iff.1 hB).2.2.2 K ⟨y, hy, hcl x hxK y hyx.symm fun h => hS'B y h hy⟩ ?_
      intro u _ v hv huv huK
      exact hcl u huK v huv fun h => hS'B v h hv
    have hK'A : K' ⊆ A := by
      intro v hv
      have hvS' : v ∉ S' := by
        have : v ∈ K ∪ K' := Or.inr hv
        rw [hu] at this; exact this
      have hvK : v ∉ K := fun h => Set.disjoint_left.1 hd h hv
      by_contra hvA
      have hvS : v ∉ nbr H A := fun h => hvK (hSK v h hvS')
      have : v ∈ A ∪ B := by rw [hU]; exact hvS
      rcases this with h | h
      · exact hvA h
      · exact hvK (hBK h)
    have := hA.2 S' K' hS' hK' hK'A
    subst this
    exact hne hn'.symm
  have hxu : x ∈ K ∪ K' := by rw [hu]; exact hxS'
  rcases hxu with hx | hx
  · exact main K K' hd hu ((hL _).2 (Or.inr rfl)) hn hn' hx
  · exact main K' K hd.symm (by rw [Set.union_comm, hu]) ((hL _).2 (Or.inl rfl)) hn' hn hx

/-- Lemma 3.1(c) of the paper. -/
theorem leaves_disjoint {A B : Set V} (hA : IsLeaf H A) (hB : IsLeaf H B) (hAB : A ≠ B) :
    Disjoint A B := by
  obtain ⟨hS, hSA, A', hAA', hU, _, _, hLA⟩ := leaf_data hH hA
  obtain ⟨hS', hSB, B', hBB', hU', hB', hnB', hLB⟩ := leaf_data hH hB
  by_cases heq : nbr H B = nbr H A
  · rw [heq] at hSB
    rcases (hLA B).1 hSB with h | h
    · exact absurd h.symm hAB
    · rw [h]; exact hAA'
  · have hd := sep_disjoint_leaf hH hA hS' heq
    by_contra hnd
    obtain ⟨z, hzA, hzB⟩ := Set.not_disjoint_iff.1 hnd
    refine hAB (hB.2 (nbr H A) A hS hSA ?_)
    refine (isSide_iff.1 hSA).2.2.2 B ⟨z, hzA, hzB⟩ ?_
    intro u _ v hv huv huB
    by_contra hvB
    exact Set.disjoint_left.1 hd ⟨hvB, u, huB, huv⟩ hv

/-- Lemma 3.3 of the paper. -/
theorem leaves_room (𝒜 : Finset (Set V)) (h𝒜 : ∀ A ∈ 𝒜, IsLeaf H A) :
    𝒜.card + 4 + 2 * ∑ A ∈ 𝒜, A.ncard ≤ 2 * Nat.card V := by
  classical
  rcases 𝒜.eq_empty_or_nonempty with rfl | ⟨A₀, hA₀⟩
  · have := hH.four
    simp only [Finset.card_empty, Finset.sum_empty]
    omega
  set X : Set V := (⋃ A ∈ 𝒜, A)ᶜ with hX
  -- the triangles of the leaves lie in `X`
  have hnX : ∀ A ∈ 𝒜, nbr H A ⊆ X := by
    intro A hA v hv
    rw [hX, Set.mem_compl_iff, Set.mem_iUnion₂]
    rintro ⟨B, hB, hvB⟩
    by_cases heq : nbr H A = nbr H B
    · rw [heq] at hv; exact hv.1 hvB
    · exact Set.disjoint_left.1
        (sep_disjoint_leaf hH (h𝒜 B hB) (leaf_data hH (h𝒜 A hA)).1 heq) hv hvB
  have hside : ∀ A ∈ (𝒜 : Set (Set V)), IsSide H X A := by
    intro A hA
    have h1 := isSide_iff.1 (leaf_data hH (h𝒜 A hA)).2.1
    refine isSide_iff.2 ⟨h1.1, ?_, hnX A hA, h1.2.2.2⟩
    rw [Set.disjoint_left]
    intro v hv hvX
    exact hvX (Set.mem_iUnion₂.2 ⟨A, hA, hv⟩)
  have h3 : ∀ A ∈ 𝒜, (nbr H A).ncard = 3 := fun A hA => (leaf_data hH (h𝒜 A hA)).1.1
  have hX3 : 3 ≤ X.ncard := by
    rw [← h3 A₀ hA₀]
    exact Set.ncard_le_ncard (hnX A₀ hA₀) (Set.toFinite _)
  have hc := count hH hX3 hside
  have hc' : {K ∈ (𝒜 : Set (Set V)) | (nbr H K).ncard = 3}.ncard ≤ 𝒜.card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun K hK => hK.1) (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hc
  have hU : (⋃ A ∈ 𝒜, A).ncard = ∑ A ∈ 𝒜, A.ncard := by
    have : ∀ ℬ ⊆ 𝒜, (⋃ A ∈ ℬ, A).ncard = ∑ A ∈ ℬ, A.ncard := by
      intro ℬ
      induction ℬ using Finset.induction_on with
      | empty => intro _; simp
      | insert B ℬ hB ih =>
        intro hs
        rw [Finset.sum_insert hB, ← ih fun x hx => hs (Finset.mem_insert_of_mem hx),
          Finset.set_biUnion_insert]
        refine Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _)
        rw [Set.disjoint_iUnion₂_right]
        intro C hC
        exact leaves_disjoint hH (h𝒜 B (hs (Finset.mem_insert_self _ _)))
          (h𝒜 C (hs (Finset.mem_insert_of_mem hC))) (by rintro rfl; exact hB hC)
    exact this 𝒜 subset_rfl
  have hN := Set.ncard_add_ncard_compl (⋃ A ∈ 𝒜, A) (Set.toFinite _) (Set.toFinite _)
  rw [← hX, hU] at hN
  omega

end PlaneGraph.LeavesProof
