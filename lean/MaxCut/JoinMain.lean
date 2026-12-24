module

public import MaxCut.JoinPart
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith

/-! # Joins in triangulations: the count at the end, Theorem 1.2 of the paper -/

@[expose] public section

namespace PlaneGraph.JoinProof

section
variable {V : Type*} [Finite V] {H : SimpleGraph V} {R : Rotation H} {T : Set V}

theorem exists_leaf {S K : Set V} (hS : IsSeparatingTriangle H S) (hK : IsSide H S K) :
    ∃ A, IsLeaf H A ∧ A ⊆ K := by
  obtain ⟨A, ⟨hAK, S', hS', hA⟩, hmin⟩ := Set.exists_min_image
    {A : Set V | A ⊆ K ∧ ∃ S, IsSeparatingTriangle H S ∧ IsSide H S A} (fun A => A.ncard)
    (Set.toFinite _) ⟨K, subset_rfl, S, hS, hK⟩
  refine ⟨A, ⟨⟨S', hS', hA⟩, ?_⟩, hAK⟩
  intro S'' K' hS'' hK' hsub
  exact Set.eq_of_subset_of_ncard_le hsub (hmin K' ⟨hsub.trans hAK, S'', hS'', hK'⟩)
    (Set.toFinite _)

theorem sum_card {P : Finset (Set V)} (hP : IsPart P) : ∑ X ∈ P, X.ncard = Nat.card V := by
  classical
  have := Fintype.ofFinite V
  choose f hf _ using hP.2
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := f) (t := P) (fun v _ => (hf v).1)]
  refine Finset.sum_congr rfl fun X hX => ?_
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext v
  simp only [Set.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hv => part_eq hP (hf v).1 hX (hf v).2 hv, fun h => h ▸ (hf v).2⟩

/-- The ends contained in `T` are at most as many as the leaves contained in `T`. -/
theorem ends_in (hH : IsTriangulation H R) (hT : Even T.ncard) {P : Finset (Set V)}
    (hP : Opt H T P) :
    {p | p ∈ ends (big H T P) (Dir H T) ∧ p.2 ⊆ T}.ncard ≤ leavesIn H T := by
  classical
  have h : ∀ p : Set V × Set V, ∃ A : Set V, p ∈ ends (big H T P) (Dir H T) →
      IsLeaf H A ∧ A ⊆ p.2 := by
    intro p
    by_cases hp : p ∈ ends (big H T P) (Dir H T)
    · obtain ⟨h1, h2, -⟩ := dir_sep hH (mem_big.1 hp.1).2 hp.2.1
      obtain ⟨A, hA⟩ := exists_leaf h1 h2
      exact ⟨A, fun _ => hA⟩
    · exact ⟨∅, fun h => absurd h hp⟩
  choose A hA using h
  refine Set.ncard_le_ncard_of_injOn A ?_ ?_ (Set.toFinite _)
  · rintro p ⟨hp, hpT⟩
    exact ⟨(hA p hp).1, (hA p hp).2.trans hpT⟩
  · rintro p ⟨hp, -⟩ p' ⟨hp', -⟩ hpp'
    refine ends_disjoint (laminar hH hT hP) hp hp' ?_
    obtain ⟨⟨S, _, hS⟩, _⟩ := (hA p hp).1
    obtain ⟨v, hv⟩ := side_nonempty hS
    exact ⟨v, (hA p hp).2 hv, (hA p' hp').2 (hpp' ▸ hv)⟩

open Classical in
/-- Every other end contains a class that loses something. -/
theorem ends_out (hH : IsTriangulation H R) (hT : Even T.ncard) {P : Finset (Set V)}
    (hP : Opt H T P) :
    ∑ X ∈ P with ¬ 4 ≤ cc H T X, oddComps H T X +
      {p | p ∈ ends (big H T P) (Dir H T) ∧ ¬ p.2 ⊆ T}.ncard ≤
        ∑ X ∈ P with ¬ 4 ≤ cc H T X, X.ncard := by
  have := Fintype.ofFinite V
  have h : ∀ p : Set V × Set V, ∃ Z : Set V, p ∈ ends (big H T P) (Dir H T) → ¬ p.2 ⊆ T →
      Z ∈ P ∧ ¬ 4 ≤ cc H T Z ∧ Z ⊆ p.2 ∧ oddComps H T Z + 1 ≤ Z.ncard := by
    intro p
    by_cases hp : p ∈ ends (big H T P) (Dir H T)
    swap
    · exact ⟨∅, fun h => absurd h hp⟩
    by_cases hpT : p.2 ⊆ T
    · exact ⟨∅, fun _ h => absurd hpT h⟩
    obtain ⟨v, hv, hvT⟩ := Set.not_subset.1 hpT
    obtain ⟨Z, ⟨hZ, hvZ⟩, -⟩ := hP.part.2 v
    refine ⟨Z, fun _ _ => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hp
    have hne : p.1 ≠ Z := by
      intro h
      exact Set.disjoint_left.1 (side_disjoint h2.1) hv (h ▸ hvZ)
    have hsub : Z ⊆ p.2 := by
      refine (nocut hH hT hP (mem_big.1 h1).1 (mem_big.1 h1).2 h2 hZ hne).resolve_right ?_
      intro hd
      exact Set.disjoint_left.1 hd hvZ (Or.inl hv)
    have hnb : ¬ 4 ≤ cc H T Z := fun h => h3 Z (mem_big.2 ⟨hZ, h⟩) hsub
    obtain ⟨h4, h5⟩ := notBig_le hH hT ⟨v, hvZ⟩ hnb
    refine ⟨hZ, hnb, hsub, ?_⟩
    by_contra hlt
    obtain ⟨x, hx, rfl⟩ := h5 (by omega)
    rw [Set.mem_singleton_iff] at hvZ
    exact hvT (hvZ ▸ hx)
  choose Z hZ using h
  have hcard : {p | p ∈ ends (big H T P) (Dir H T) ∧ ¬ p.2 ⊆ T}.ncard =
      ((P.filter fun X => ¬ 4 ≤ cc H T X).filter fun X =>
        X ∈ Z '' {p | p ∈ ends (big H T P) (Dir H T) ∧ ¬ p.2 ⊆ T}).card := by
    have hinj : Set.InjOn Z {p | p ∈ ends (big H T P) (Dir H T) ∧ ¬ p.2 ⊆ T} := by
      rintro p ⟨hp, hpT⟩ p' ⟨hp', hpT'⟩ hpp'
      refine ends_disjoint (laminar hH hT hP) hp hp' ?_
      obtain ⟨v, hv⟩ := part_ne hP.part (hZ p hp hpT).1
      exact ⟨v, (hZ p hp hpT).2.2.1 hv, (hZ p' hp' hpT').2.2.1 (hpp' ▸ hv)⟩
    rw [← hinj.ncard_image, ← Set.ncard_coe_finset]
    congr 1
    ext X
    simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq]
    refine ⟨fun hX => ⟨?_, hX⟩, fun hX => hX.2⟩
    obtain ⟨p, ⟨hp, hpT⟩, rfl⟩ := hX
    exact ⟨(hZ p hp hpT).1, (hZ p hp hpT).2.1⟩
  rw [hcard, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun X hX => ?_
  rw [Finset.mem_filter] at hX
  split_ifs with h
  · obtain ⟨p, ⟨hp, hpT⟩, rfl⟩ := h
    exact (hZ p hp hpT).2.2.2
  · exact (notBig_le hH hT (part_ne hP.part hX.1) hX.2).1

theorem opt_le (hH : IsTriangulation H R) (hT : Even T.ncard) {P : Finset (Set V)}
    (hP : Opt H T P) :
    2 * ∑ X ∈ P, oddComps H T X ≤ 2 * Nat.card V + (leavesIn H T - 4) := by
  classical
  have h1 := ends_in hH hT hP
  have h2 := ends_out hH hT hP
  have h3 := sum_card hP.part
  have h4 := sum_dirs (big H T P) (Dir H T)
  have h5 : (ends (big H T P) (Dir H T)).ncard ≤
      {p | p ∈ ends (big H T P) (Dir H T) ∧ p.2 ⊆ T}.ncard +
        {p | p ∈ ends (big H T P) (Dir H T) ∧ ¬ p.2 ⊆ T}.ncard := by
    refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    intro p hp
    by_cases h : p.2 ⊆ T
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  have h6 : 2 * ∑ X ∈ big H T P, oddComps H T X + 4 * (big H T P).card ≤
      2 * ∑ X ∈ big H T P, X.ncard + ∑ X ∈ big H T P, {K | Dir H T X K}.ncard := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, mul_comm 4, ← smul_eq_mul,
      ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun X hX => ?_
    rw [mem_big] at hX
    exact big_le hH hT (part_ne hP.part hX.1) hX.2
  have h7 := Finset.sum_filter_add_sum_filter_not P (fun X => 4 ≤ cc H T X) (oddComps H T)
  have h8 := Finset.sum_filter_add_sum_filter_not P (fun X => 4 ≤ cc H T X) Set.ncard
  have hb : big H T P = P.filter fun X => 4 ≤ cc H T X := by
    ext X; rw [mem_big, Finset.mem_filter]
  rw [← hb] at h7 h8
  rcases Nat.eq_zero_or_pos (big H T P).card with h0 | h0
  · rw [Finset.card_eq_zero] at h0
    rw [h0, Finset.sum_empty] at h7 h8
    omega
  · obtain ⟨n, hn⟩ : ∃ n, (big H T P).card = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
    have h9 := occ_le (laminar hH hT hP) n _ subset_rfl hn
    omega

/-- Theorem 1.2 of the paper. -/
theorem join_bound (hH : IsTriangulation H R) (T : Set V) (hT : Even T.ncard) :
    ∃ F, IsJoin H T F ∧ 4 * F.ncard ≤ 2 * Nat.card V + (leavesIn H T - 4) := by
  obtain ⟨F, hF, P₀, hP₀, hle⟩ := exists_join_partition H hH.connected T hT
  obtain ⟨P, hP⟩ := exists_opt H T hP₀
  have h1 := hP.max P₀ hP₀
  have h2 := opt_le hH hT hP
  exact ⟨F, hF, by omega⟩

end

/-- **Joins in triangulations** (Theorem 1.2 of the paper).  In a plane triangulation with `N`
vertices, every set `T` of an even number of vertices has a `T`-join with at most
`N / 2 + max (0, l - 4) / 4` edges, where `l` is the number of leaves contained in `T`. -/
theorem join_in_triangulation {V : Type} [Fintype V] (H : SimpleGraph V) (R : Rotation H)
    (hH : IsTriangulation H R) (T : Set V) (hT : Even T.ncard) :
    ∃ F, IsJoin H T F ∧
      (F.ncard : ℚ) ≤ (Fintype.card V : ℚ) / 2 + max 0 ((leavesIn H T : ℚ) - 4) / 4 := by
  obtain ⟨F, hF, h⟩ := join_bound hH T hT
  refine ⟨F, hF, ?_⟩
  rw [Nat.card_eq_fintype_card] at h
  rcases Nat.le_total (leavesIn H T) 4 with hl | hl
  · have h' : 4 * F.ncard ≤ 2 * Fintype.card V := by omega
    have h'' : (4 : ℚ) * F.ncard ≤ 2 * Fintype.card V := by exact_mod_cast h'
    have := le_max_left (0 : ℚ) ((leavesIn H T : ℚ) - 4)
    linarith
  · have h' : 4 * F.ncard + 4 ≤ 2 * Fintype.card V + leavesIn H T := by omega
    have h'' : (4 : ℚ) * F.ncard + 4 ≤ 2 * Fintype.card V + leavesIn H T := by exact_mod_cast h'
    have := le_max_right (0 : ℚ) ((leavesIn H T : ℚ) - 4)
    linarith

end PlaneGraph.JoinProof
