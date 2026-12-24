module

public import MaxCut.JoinBasic
public import Mathlib.Data.Set.Finite.Lemmas

/-! # Joins in triangulations: how many directions are occupied (Lemma 2.4 of the paper, abstract) -/

@[expose] public section

namespace PlaneGraph.JoinProof
variable {V : Type*}

/-- What is used about the big classes `B` and their directions `D X K`. -/
structure Laminar (B : Finset (Set V)) (D : Set V → Set V → Prop) : Prop where
  ne : ∀ X ∈ B, X.Nonempty
  disj : ∀ X ∈ B, ∀ K, D X K → Disjoint K X
  eq : ∀ X ∈ B, ∀ K K', D X K → D X K' → (K ∩ K').Nonempty → K = K'
  /-- if `Y` is not in the direction `K` of `X`, a direction of `Y` that meets `K` contains `X` -/
  up : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → ∀ K L, D X K → D Y L → ¬ Y ⊆ K → (K ∩ L).Nonempty → X ⊆ L
  /-- if `Y` is in the direction `K` of `X`, a direction of `Y` without `X` is contained in `K` -/
  down : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → ∀ K L, D X K → D Y L → Y ⊆ K → ¬ X ⊆ L → L ⊆ K

/-- The occupied directions of the classes in `F`. -/
def occ (F : Finset (Set V)) (D : Set V → Set V → Prop) : Set (Set V × Set V) :=
  {p | p.1 ∈ F ∧ D p.1 p.2 ∧ ∃ Y ∈ F, Y ⊆ p.2}

theorem occ_le [Finite V] {B : Finset (Set V)} {D : Set V → Set V → Prop} (hB : Laminar B D) :
    ∀ n : ℕ, ∀ F ⊆ B, F.card = n + 1 → (occ F D).ncard ≤ 2 * n := by
  classical
  have self : ∀ X ∈ B, ∀ K, D X K → ¬ X ⊆ K := by
    intro X hX K hK h
    obtain ⟨x, hx⟩ := hB.ne X hX
    exact Set.disjoint_left.1 (hB.disj X hX K hK) (h hx) hx
  intro n
  induction n with
  | zero =>
    intro F hF hc
    obtain ⟨X, rfl⟩ := Finset.card_eq_one.1 hc
    have : occ {X} D = ∅ := by
      ext p
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, Y, hY, hYK⟩
      rw [Finset.mem_singleton] at h1 hY
      rw [hY, ← h1] at hYK
      exact self _ (hF (Finset.mem_singleton.2 h1)) _ h2 hYK
    rw [this, Set.ncard_empty]
  | succ n ih =>
    intro F hF hc
    by_cases he : (occ F D).Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.1 he, Set.ncard_empty]; omega
    obtain ⟨⟨X, K⟩, ⟨hX, hK, Y, hY, hYK⟩, hmin⟩ :=
      Set.exists_min_image (occ F D) (fun p => p.2.ncard) (Set.toFinite _) he
    simp only at hX hK hYK
    have hXY : X ≠ Y := by
      rintro rfl
      exact self X (hF hX) K hK hYK
    have hsub : occ F D ⊆ (occ (F.erase Y) D ∪ {p | p ∈ occ F D ∧ p.1 = Y}) ∪
        {p | p ∈ occ F D ∧ p.1 ≠ Y ∧ ∀ Z ∈ F, Z ⊆ p.2 → Z = Y} := by
      rintro ⟨Z, L⟩ hp
      by_cases hZ : Z = Y
      · exact Or.inl (Or.inr ⟨hp, hZ⟩)
      by_cases hall : ∀ W ∈ F, W ⊆ L → W = Y
      · exact Or.inr ⟨hp, hZ, hall⟩
      push Not at hall
      obtain ⟨W, hW, hWL, hWY⟩ := hall
      exact Or.inl (Or.inl ⟨Finset.mem_erase.2 ⟨hZ, hp.1⟩, hp.2.1, W,
        Finset.mem_erase.2 ⟨hWY, hW⟩, hWL⟩)
    have h1 : {p | p ∈ occ F D ∧ p.1 = Y}.ncard ≤ 1 := by
      have key : ∀ L, (Y, L) ∈ occ F D → X ⊆ L := by
        intro L hL
        by_contra hXL
        have hLK := hB.down X (hF hX) Y (hF hY) hXY K L hK hL.2.1 hYK hXL
        have hlt : L.ncard < K.ncard := by
          refine Set.ncard_lt_ncard ⟨hLK, ?_⟩ (Set.toFinite _)
          intro hKL
          exact self Y (hF hY) L hL.2.1 (hYK.trans hKL)
        have := hmin (Y, L) hL
        simp only at this
        omega
      rw [Set.ncard_le_one (Set.toFinite _)]
      rintro ⟨Z, L⟩ ⟨hL, hZ⟩ ⟨Z', L'⟩ ⟨hL', hZ'⟩
      simp only at hZ hZ'
      subst hZ
      subst hZ'
      obtain ⟨x, hx⟩ := hB.ne X (hF hX)
      rw [hB.eq _ (hF hY) L L' hL.2.1 hL'.2.1 ⟨x, key L hL hx, key L' hL' hx⟩]
    have h2 : {p | p ∈ occ F D ∧ p.1 ≠ Y ∧ ∀ Z ∈ F, Z ⊆ p.2 → Z = Y}.ncard ≤ 1 := by
      rw [Set.ncard_le_one (Set.toFinite _)]
      rintro ⟨Z, L⟩ ⟨⟨hZ, hL, W, hW, hWL⟩, hZY, hall⟩ ⟨Z', L'⟩ ⟨⟨hZ', hL', W', hW', hWL'⟩, hZY', hall'⟩
      simp only at hZ hL hWL hZY hall hZ' hL' hWL' hZY' hall'
      have hYL : Y ⊆ L := hall W hW hWL ▸ hWL
      have hYL' : Y ⊆ L' := hall' W' hW' hWL' ▸ hWL'
      obtain ⟨y, hy⟩ := hB.ne Y (hF hY)
      by_cases hZZ : Z = Z'
      · subst hZZ
        rw [hB.eq Z (hF hZ) L L' hL hL' ⟨y, hYL hy, hYL' hy⟩]
      · exfalso
        have := hB.up Z (hF hZ) Z' (hF hZ') hZZ L L' hL hL'
          (fun h => hZY' (hall Z' hZ' h)) ⟨y, hYL hy, hYL' hy⟩
        exact hZY (hall' Z hZ this)
    have h3 := ih (F.erase Y) ((Finset.erase_subset _ _).trans hF)
      (by rw [Finset.card_erase_of_mem hY]; omega)
    have h4 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have h5 := Set.ncard_union_le (occ (F.erase Y) D) {p | p ∈ occ F D ∧ p.1 = Y}
    omega

/-- The ends of the classes in `B`: directions that contain no class of `B`. -/
def ends (B : Finset (Set V)) (D : Set V → Set V → Prop) : Set (Set V × Set V) :=
  {p | p.1 ∈ B ∧ D p.1 p.2 ∧ ∀ Y ∈ B, ¬ Y ⊆ p.2}

/-- Lemma 2.5 of the paper: ends are pairwise disjoint. -/
theorem ends_disjoint {B : Finset (Set V)} {D : Set V → Set V → Prop} (hB : Laminar B D)
    {p p' : Set V × Set V} (hp : p ∈ ends B D) (hp' : p' ∈ ends B D)
    (hm : (p.2 ∩ p'.2).Nonempty) : p = p' := by
  obtain ⟨X, K⟩ := p
  obtain ⟨Y, L⟩ := p'
  obtain ⟨h1, h2, h3⟩ := hp
  obtain ⟨h1', h2', h3'⟩ := hp'
  simp only at h1 h2 h3 h1' h2' h3' hm
  by_cases hXY : X = Y
  · subst hXY
    rw [hB.eq X h1 K L h2 h2' hm]
  · exact absurd (hB.up X h1 Y h1' hXY K L h2 h2' (h3 Y h1') hm) (h3' X h1)

/-- The number of directions, split into ends and occupied ones. -/
theorem sum_dirs [Finite V] (B : Finset (Set V)) (D : Set V → Set V → Prop) :
    ∑ X ∈ B, {K | D X K}.ncard = (ends B D).ncard + (occ B D).ncard := by
  classical
  have := Fintype.ofFinite V
  have hu : ends B D ∪ occ B D = {p : Set V × Set V | p.1 ∈ B ∧ D p.1 p.2} := by
    ext p
    constructor
    · rintro (h | h) <;> exact ⟨h.1, h.2.1⟩
    · rintro ⟨h1, h2⟩
      by_cases h : ∃ Y ∈ B, Y ⊆ p.2
      · exact Or.inr ⟨h1, h2, h⟩
      · push Not at h
        exact Or.inl ⟨h1, h2, h⟩
  have hd : Disjoint (ends B D) (occ B D) := by
    rw [Set.disjoint_left]
    rintro p ⟨-, -, h⟩ ⟨-, -, Y, hY, hYp⟩
    exact h Y hY hYp
  rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), hu,
    Set.ncard_eq_toFinset_card', Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := B)]
  · refine Finset.sum_congr rfl fun X hX => ?_
    rw [Set.ncard_eq_toFinset_card']
    refine Finset.card_bij (fun K _ => (X, K)) ?_ ?_ ?_
    · intro K hK
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter] at hK ⊢
      exact ⟨⟨hX, hK⟩, trivial⟩
    · intro K _ K' _ h
      exact (Prod.mk.inj h).2
    · rintro ⟨X', K⟩ hK
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter] at hK
      obtain ⟨⟨h1, h2⟩, rfl⟩ := hK
      exact ⟨K, by simpa using h2, rfl⟩
  · intro p hp
    simp only [Finset.mem_coe, Set.mem_toFinset, Set.mem_ofPred_eq] at hp
    exact hp.1

end PlaneGraph.JoinProof
