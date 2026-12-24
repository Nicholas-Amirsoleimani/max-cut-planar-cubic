module

public import MaxCut.FstDist

/-! # The classes of the partition, and the count of the odd components -/

@[expose] public section

namespace PlaneGraph.FstProof
open Finset
open scoped symmDiff

variable {V : Type*} [DecidableEq V]
variable {H : SimpleGraph V} {U : V → ZMod 2} {f : V → ℕ}

/-- The class of `u`: the vertices of the same height that are connected with `u` through edges with
at least one lower end. -/
def cls (H : SimpleGraph V) (f : V → ℕ) (u : V) : Set V :=
  {v | f v = f u ∧ (lev H f (2 * f u)).Reachable v u}

/-- The component of `v` in `H - X`. -/
def comp (H : SimpleGraph V) (X : Set V) (v : V) : Set V :=
  {y | ∃ (hy : y ∈ Xᶜ) (hv : v ∈ Xᶜ), (H.induce Xᶜ).Reachable ⟨y, hy⟩ ⟨v, hv⟩}

theorem mem_cls (u : V) : u ∈ cls H f u := ⟨rfl, SimpleGraph.Reachable.refl _⟩

theorem cls_eq {u v : V} (h : v ∈ cls H f u) : cls H f v = cls H f u := by
  obtain ⟨h1, h2⟩ := h
  ext z
  simp only [cls, Set.mem_ofPred_eq, h1]
  exact ⟨fun h => ⟨h.1, h.2.trans h2⟩, fun h => ⟨h.1, h.2.trans h2.symm⟩⟩

theorem mem_comp {X : Set V} {v : V} (hv : v ∉ X) : v ∈ comp H X v :=
  ⟨hv, hv, SimpleGraph.Reachable.refl _⟩

theorem comp_isSide {X : Set V} {v : V} (hv : v ∉ X) : IsSide H X (comp H X v) := by
  refine ⟨(H.induce Xᶜ).connectedComponentMk ⟨v, hv⟩, ?_⟩
  ext y
  simp only [comp, Set.mem_ofPred_eq, Set.mem_image, SimpleGraph.ConnectedComponent.mem_supp_iff,
    SimpleGraph.ConnectedComponent.eq, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨h1, _, h⟩ => ⟨h1, h⟩, fun ⟨h1, h⟩ => ⟨h1, hv, h⟩⟩

theorem comp_closed {X : Set V} {v a b : V} (ha : a ∈ comp H X v) (hab : H.Adj a b) (hb : b ∉ X) :
    b ∈ comp H X v := by
  obtain ⟨h1, h2, h3⟩ := ha
  refine ⟨hb, h2, SimpleGraph.Reachable.trans ?_ h3⟩
  exact SimpleGraph.Adj.reachable (G := H.induce Xᶜ) hab.symm

/-- A set that is closed under steps outside `X` contains whole components of `H - X`. -/
theorem comp_sub {X S : Set V} (hS : ∀ a b, a ∈ S → H.Adj a b → a ∉ X → b ∉ X → b ∈ S) {v y : V}
    (hv : v ∈ S) (hy : y ∈ comp H X v) : y ∈ S := by
  obtain ⟨h1, h2, h3⟩ := hy
  obtain ⟨p⟩ := h3.symm
  have key : ∀ (a b : ↥(Xᶜ)) (p : (H.induce Xᶜ).Walk a b), a.1 ∈ S → b.1 ∈ S := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a c b hadj p ih => exact fun ha => ih (hS a.1 c.1 ha hadj a.2 c.2)
  exact key _ _ p hv

section
variable (hd : IsDist H U f) {x0 : V} {F : Finset (Sym2 V)} (hF : IsJ H (U + dl x0) F)
  (hFc : F.card = f x0)
include hd hF hFc

/-- The ends of an edge of a smallest join lie in different classes. -/
theorem notMem_cls {u v : V} (h : s(u, v) ∈ F) : v ∉ cls H f u := by
  rintro ⟨h1, h2⟩
  obtain ⟨e0, he0⟩ := hd.atMostOne (s := 2 * f u) (w := u) le_rfl hF hFc
  exact (he0 u v (SimpleGraph.Reachable.refl _) (by omega) h).2 h2

/-- At most one edge of a smallest join connects a class with a component of the rest. -/
theorem edge_unique {u v u' v' : V} (h : s(u, v) ∈ F) (h' : s(u', v') ∈ F) (hu' : u' ∈ cls H f u)
    (hv' : v' ∈ comp H (cls H f u) v) : s(u, v) = s(u', v') := by
  have hvX : v ∉ cls H f u := notMem_cls hd hF hFc h
  have hvX' : v' ∉ cls H f u := by
    have := notMem_cls hd hF hFc h'
    rwa [cls_eq hu'] at this
  have hadj : H.Adj u v := hF.sub _ h
  have hadj' : H.Adj u' v' := hF.sub _ h'
  have hKX : ∀ z, (lev H f (2 * f u)).Reachable z u → z ∉ cls H f u → f z + 1 ≤ f u := by
    intro z hz hzX
    have h1 := hd.bound hz le_rfl
    have h2 : f z ≠ f u := fun h => hzX ⟨h, hz⟩
    omega
  have hcl1 : ∀ a b, (lev H f (2 * f u)).Reachable a u → H.Adj a b → a ∉ cls H f u →
      (lev H f (2 * f u)).Reachable b u := by
    intro a b ha hab haX
    have h1 := hKX a ha haX
    have h2 := hd.lip hab.symm
    exact (SimpleGraph.Adj.reachable (G := lev H f (2 * f u)) ⟨hab.symm, by omega⟩).trans ha
  by_cases hvK : (lev H f (2 * f u)).Reachable v u
  · have hv1 := hKX v hvK hvX
    have hv2 := hd.lip hadj
    obtain ⟨e0, he0⟩ := hd.atMostOne (s := 2 * f u - 1) (w := v) (by omega) hF hFc
    have hle : ∀ z, (lev H f (2 * f u - 1)).Reachable z v → (lev H f (2 * f u)).Reachable z u := by
      intro z hz
      refine (hz.mono ?_).trans hvK
      intro a b hab
      exact ⟨hab.1, by have := hab.2; omega⟩
    have hv'D : (lev H f (2 * f u - 1)).Reachable v' v := by
      refine comp_sub (H := H) (X := cls H f u)
        (S := {z | (lev H f (2 * f u - 1)).Reachable z v}) ?_ (SimpleGraph.Reachable.refl v) hv'
      intro a b ha hab haX hbX
      have ha' : (lev H f (2 * f u - 1)).Reachable a v := ha
      have hb := hcl1 a b (hle a ha') hab haX
      have h1 := hKX a (hle a ha') haX
      have h2 := hKX b hb hbX
      exact (SimpleGraph.Adj.reachable (G := lev H f (2 * f u - 1)) ⟨hab.symm, by omega⟩).trans ha'
    have h1 := hKX v' (hle v' hv'D) hvX'
    have h2 := hd.lip hadj'
    have h3 := hu'.1
    have e1 := (he0 v u (SimpleGraph.Reachable.refl _) (by omega) (by rwa [Sym2.eq_swap])).1
    have e2 := (he0 v' u' hv'D (by omega) (by rwa [Sym2.eq_swap])).1
    rw [Sym2.eq_swap, e1, Sym2.eq_swap, e2]
  · obtain ⟨e0, he0⟩ := hd.atMostOne (s := 2 * f u) (w := u) le_rfl hF hFc
    have hv'K : ¬ (lev H f (2 * f u)).Reachable v' u := by
      intro hcon
      apply hvK
      obtain ⟨h1, h2, h3⟩ := hv'
      exact comp_sub (H := H) (X := cls H f u) (S := {z | (lev H f (2 * f u)).Reachable z u})
        (fun a b ha hab haX _ => hcl1 a b ha hab haX) hcon ⟨h2, h1, h3.symm⟩
    have e1 := (he0 u v (SimpleGraph.Reachable.refl _)
      (high_of_cross hadj (SimpleGraph.Reachable.refl _) hvK) h).1
    have e2 := (he0 u' v' hu'.2 (high_of_cross hadj' hu'.2 hv'K) h').1
    rw [e1, e2]

/-- A component that is connected with a class by an edge of a smallest join is odd. -/
theorem comp_odd [Fintype V] {T : Set V} (hT : ∀ v, v ∈ T ↔ bd F v = 1) {u v : V} (h : s(u, v) ∈ F) :
    Odd (comp H (cls H f u) v ∩ T).ncard := by
  classical
  set C := comp H (cls H f u) v with hC
  have hvX : v ∉ cls H f u := notMem_cls hd hF hFc h
  have hCX : ∀ z ∈ C, z ∉ cls H f u := fun z hz => hz.1
  have h1 : ∑ y ∈ C.toFinset, bd F y = 1 := by
    unfold bd
    rw [sum_comm, sum_eq_single_of_mem _ h]
    · have hu : u ∉ C := fun hu => hCX u hu (mem_cls u)
      have hv : v ∈ C := mem_comp hvX
      have : ∀ y ∈ C.toFinset, (if y ∈ s(u, v) then (1 : ZMod 2) else 0) = if y = v then 1 else 0 := by
        intro y hy
        have hyu : y ≠ u := by rintro rfl; exact hu (Set.mem_toFinset.1 hy)
        simp [Sym2.mem_iff, hyu]
      rw [sum_congr rfl this]
      simp [hv]
    · intro e he hne
      induction e with
      | _ a b =>
        have hab : H.Adj a b := hF.sub _ he
        have hiff : a ∈ C ↔ b ∈ C := by
          constructor
          · intro ha
            by_contra hb
            have hbX : b ∈ cls H f u := by
              by_contra hbX
              exact hb (comp_closed ha hab hbX)
            apply hne
            rw [Sym2.eq_swap]
            exact (edge_unique hd hF hFc h (by rwa [Sym2.eq_swap]) hbX ha).symm
          · intro hb
            by_contra ha
            have haX : a ∈ cls H f u := by
              by_contra haX
              exact ha (comp_closed hb hab.symm haX)
            exact hne (edge_unique hd hF hFc h he haX hb).symm
        have hs : ∀ y, (if y ∈ s(a, b) then (1 : ZMod 2) else 0) =
            (if y = a then 1 else 0) + if y = b then 1 else 0 := by
          intro y
          have := hab.ne
          by_cases h1 : y = a <;> by_cases h2 : y = b <;> simp_all [Sym2.mem_iff]
        rw [sum_congr rfl fun y _ => hs y, sum_add_distrib, sum_ite_eq', sum_ite_eq']
        simp only [Set.mem_toFinset, hiff]
        split_ifs <;> decide
  have h2 : ∑ y ∈ C.toFinset, bd F y = (((C ∩ T).ncard : ℕ) : ZMod 2) := by
    have h3 : ∀ y ∈ C.toFinset, bd F y = if y ∈ T then 1 else 0 := by
      intro y _
      have := hT y
      by_cases h : y ∈ T
      · rw [ite_eq_left h]; exact this.1 h
      · rw [ite_eq_right h]
        have h5 : bd F y ≠ 1 := fun h' => h (this.2 h')
        revert h5; generalize bd F y = a; revert a; decide
    rw [sum_congr rfl h3, sum_boole, Set.ncard_eq_toFinset_card']
    congr 2
    ext y; simp
  rw [h2] at h1
  exact ZMod.natCast_eq_one_iff_odd.1 h1

theorem count_le [Fintype V] {T : Set V} (hT : ∀ v, v ∈ T ↔ bd F v = 1) :
    ∃ P : Finset (Set V), IsPart P ∧ 2 * F.card ≤ ∑ X ∈ P, oddComps H T X := by
  classical
  refine ⟨univ.image (cls H f), ⟨?_, ?_⟩, ?_⟩
  · intro h
    obtain ⟨u, _, hu⟩ := mem_image.1 h
    exact (hu ▸ mem_cls u : u ∈ (∅ : Set V))
  · intro v
    refine ⟨cls H f v, ⟨mem_image_of_mem _ (mem_univ _), mem_cls v⟩, ?_⟩
    rintro X ⟨hX, hv⟩
    obtain ⟨u, _, rfl⟩ := mem_image.1 hX
    exact (cls_eq hv).symm
  · set A : Finset (V × V) := univ.filter fun p => s(p.1, p.2) ∈ F with hA
    have hcard : A.card = 2 * F.card := by
      have hmap : (A : Set (V × V)).MapsTo (fun p : V × V => s(p.1, p.2)) (F : Set (Sym2 V)) :=
        fun p hp => (mem_filter.1 hp).2
      rw [card_eq_sum_card_fiberwise hmap, mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun e he => ?_
      induction e with
      | _ a b =>
        have hab : H.Adj a b := hF.sub _ he
        have : A.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
          ext ⟨x, y⟩
          simp only [hA, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq,
            Sym2.eq_iff]
          constructor
          · exact fun h => h.2
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨he, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨by rwa [Sym2.eq_swap], Or.inr ⟨rfl, rfl⟩⟩
        rw [this, card_pair]
        simp [hab.ne]
    set O : Set V → Finset (Set V) := fun X => {K | IsSide H X K ∧ Odd (K ∩ T).ncard}.toFinset with hO
    have hsum : ∑ X ∈ univ.image (cls H f), oddComps H T X = ((univ.image (cls H f)).sigma O).card := by
      rw [card_sigma]
      refine sum_congr rfl fun X _ => ?_
      rw [oddComps, Set.ncard_eq_toFinset_card']
    rw [hsum, ← hcard]
    refine card_le_card_of_injOn (fun p => ⟨cls H f p.1, comp H (cls H f p.1) p.2⟩) ?_ ?_
    · rintro ⟨u, v⟩ hp
      have h : s(u, v) ∈ F := (mem_filter.1 hp).2
      refine mem_coe.2 (mem_sigma.2 ⟨mem_image_of_mem _ (mem_univ _), ?_⟩)
      simp only [hO, Set.mem_toFinset]
      exact ⟨comp_isSide (notMem_cls hd hF hFc h), comp_odd hd hF hFc hT h⟩
    · rintro ⟨u, v⟩ hp ⟨u', v'⟩ hp' heq
      have h : s(u, v) ∈ F := (mem_filter.1 hp).2
      have h' : s(u', v') ∈ F := (mem_filter.1 hp').2
      simp only [Sigma.mk.injEq] at heq
      obtain ⟨h1, h2⟩ := heq
      have h2 := eq_of_heq h2
      have hu' : u' ∈ cls H f u := h1 ▸ mem_cls u'
      have hvX' : v' ∉ cls H f u' := notMem_cls hd hF hFc h'
      have hvX : v ∉ cls H f u := notMem_cls hd hF hFc h
      have hv' : v' ∈ comp H (cls H f u) v := by rw [h2]; exact mem_comp hvX'
      rcases Sym2.eq_iff.1 (edge_unique hd hF hFc h h' hu' hv') with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [h3, h4]
      · exact absurd (h4 ▸ hu') hvX

end

omit [DecidableEq V] in
/-- The half of the min-max theorem of Frank, Sebő and Tardos (1984) that is needed: some `T`-join is
not larger than half the number of odd components, summed over the classes of some partition. -/
theorem exists_join_partition [Finite V] (H : SimpleGraph V) (hH : H.Connected) (T : Set V)
    (hT : Even T.ncard) :
    ∃ F, IsJoin H T F ∧ ∃ P : Finset (Set V), IsPart P ∧ 2 * F.ncard ≤ ∑ X ∈ P, oddComps H T X := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨x0⟩ := hH.nonempty
  set t : V → ZMod 2 := fun v => if v ∈ T then 1 else 0 with ht
  set U : V → ZMod 2 := t + dl x0 with hU
  have hUt : U + dl x0 = t := by
    funext z
    simp only [hU, Pi.add_apply]
    generalize dl _ z = a
    generalize t z = b
    revert a b; decide
  obtain ⟨J, hJ⟩ := exists_join hH x0 T.toFinset
  have hJ' : IsJ H t J := by
    refine hJ.congr ?_
    funext v
    have h0 : ((T.toFinset.card : ℕ) : ZMod 2) = 0 := by
      rw [← Set.ncard_eq_toFinset_card']; exact ZMod.natCast_eq_zero_iff_even.2 hT
    simp only [Pi.add_apply, h0, zero_mul, add_zero, Set.mem_toFinset, ht]
  have hne : ∀ x, ∃ n, ∃ F, IsJ H (U + dl x) F ∧ F.card = n := by
    intro x
    obtain ⟨K, hK⟩ := exists_path (hH.preconnected x0 x)
    refine ⟨_, J ∆ K, (hJ'.symmDiff hK).congr ?_, rfl⟩
    funext z
    simp only [hU, Pi.add_apply]
    ring
  have hd : IsDist H U (fun x => Nat.find (hne x)) :=
    ⟨fun x F hF => Nat.find_min' (hne x) ⟨F, hF, rfl⟩, fun x => Nat.find_spec (hne x)⟩
  obtain ⟨F, hF, hFc⟩ := hd.ex x0
  have hbd : ∀ v, v ∈ T ↔ bd F v = 1 := by
    intro v
    rw [hF.bd, hUt]
    by_cases h : v ∈ T <;> simp [ht, h]
  obtain ⟨P, hP, hle⟩ := count_le hd hF hFc hbd
  refine ⟨(F : Set (Sym2 V)), ⟨fun e he => hF.sub e he, fun v => ?_⟩, P, hP, ?_⟩
  · rw [hbd v, bd, sum_boole, ZMod.natCast_eq_one_iff_odd]
    have : {e ∈ (F : Set (Sym2 V)) | v ∈ e} = ((F.filter fun e => v ∈ e : Finset (Sym2 V)) : Set (Sym2 V)) := by
      ext e; simp
    rw [this, Set.ncard_coe_finset]
  · rwa [Set.ncard_coe_finset]

end PlaneGraph.FstProof
