module

public import MaxCut.LeavesDarts

/-! # Leaves: Lemma 3.2 of the paper -/

@[expose] public section

namespace PlaneGraph.LeavesProof

variable {V : Type*} [Finite V] {H : SimpleGraph V} {R : Rotation H} (hH : IsTriangulation H R)

/-- The darts from `S = nbr H A` to `A` after which a vertex of `S` follows. -/
def exits (R : Rotation H) (A : Set V) : Set H.Dart :=
  {d ∈ dts H (nbr H A) A | (R.next d).snd ∈ nbr H A}

/-- The darts from `S = nbr H A` to `A` after which a vertex of `A` follows. -/
def stays (R : Rotation H) (A : Set V) : Set H.Dart :=
  {d ∈ dts H (nbr H A) A | (R.next d).snd ∈ A}

/-- The vertices in `A` with a neighbor outside. -/
def outer (H : SimpleGraph V) (A : Set V) : Set V := {v ∈ A | ∃ s ∈ nbr H A, H.Adj v s}

omit [Finite V] in
theorem mem_or_nbr {A : Set V} {u v : V} (hu : u ∈ A) (h : H.Adj u v) : v ∈ A ∨ v ∈ nbr H A := by
  by_cases hv : v ∈ A
  · exact Or.inl hv
  · exact Or.inr ⟨hv, u, hu, h⟩

omit [Finite V] in
theorem disj_nbr (A : Set V) : Disjoint A (nbr H A) := by
  rw [Set.disjoint_left]
  exact fun v h1 h2 => h2.1 h1

theorem dts_union_self (H : SimpleGraph V) {X Y : Set V} (h : Disjoint X Y) :
    (dts H (X ∪ Y) (X ∪ Y)).ncard =
      (dts H X X).ncard + 2 * (dts H X Y).ncard + (dts H Y Y).ncard := by
  rw [dts_union_left H _ h, dts_union_right H X h, dts_union_right H Y h, dts_comm H Y X]
  omega

include hH

/-- For every vertex in `S`, a dart to `A` is followed by a dart to `S`. -/
theorem three_exits {A : Set V} (hS : IsSeparatingTriangle H (nbr H A)) :
    3 ≤ (exits R A).ncard := by
  rw [← hS.1]
  refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
    (Set.ncard_image_le (f := fun d : H.Dart => d.fst) (Set.toFinite _))
  intro s hs
  by_contra hcon
  obtain ⟨s', hs', hne⟩ := Set.exists_ne_of_one_lt_ncard (by rw [hS.1]; norm_num) s
  obtain ⟨u, hu, hsu⟩ := hs.2
  refine hs'.1 (closed_nbrs R (Q := A) hsu.symm hu ?_ (hS.2.1 s hs s' hs' hne.symm))
  intro d hd hdA
  rcases mem_or_nbr hdA (adj_next hH d) with h | h
  · exact h
  · exact absurd ⟨d, ⟨⟨by rw [hd]; exact hs, hdA⟩, h⟩, hd⟩ hcon

theorem exits_add_stays (A : Set V) :
    (exits R A).ncard + (stays R A).ncard = (dts H (nbr H A) A).ncard := by
  rw [← Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
  · congr 1
    ext d
    constructor
    · rintro (h | h)
      · exact h.1
      · exact h.1
    · intro h
      rcases mem_or_nbr h.2 (adj_next hH d) with h' | h'
      · exact Or.inr ⟨h, h'⟩
      · exact Or.inl ⟨h, h'⟩
  · rw [Set.disjoint_left]
    exact fun d h1 h2 => h1.2.1 h2.2

/-- Every vertex in `A` with a neighbor in `S` has a dart to `S` that is followed by a dart to `A`. -/
theorem outer_add_exits {A : Set V} (hS : (nbr H A).ncard = 3)
    (hd : ∀ v ∈ A, 5 ≤ (H.neighborSet v).ncard) :
    (outer H A).ncard + (exits R A).ncard ≤ (dts H (nbr H A) A).ncard := by
  have h1 : (outer H A).ncard ≤ {d ∈ dts H A (nbr H A) | (R.next d).snd ∉ nbr H A}.ncard := by
    refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
      (Set.ncard_image_le (f := fun d : H.Dart => d.fst) (Set.toFinite _))
    rintro v ⟨hv, s, hs, hvs⟩
    by_contra hcon
    have hall : H.neighborSet v ⊆ nbr H A := by
      intro w hw
      refine closed_nbrs R (Q := nbr H A) hvs hs ?_ hw
      intro d hdv hdS
      by_contra h
      exact hcon ⟨d, ⟨⟨by rw [hdv]; exact hv, hdS⟩, h⟩, hdv⟩
    have := Set.ncard_le_ncard hall (Set.toFinite _)
    have := hd v hv
    omega
  have h2 : (exits R A).ncard ≤ {d ∈ dts H A (nbr H A) | (R.next d).snd ∈ nbr H A}.ncard := by
    have hinj : Function.Injective fun d : H.Dart => (opp R d).symm := fun d e h =>
      opp_injective hH (SimpleGraph.Dart.symm_involutive.injective h)
    rw [← Set.ncard_image_of_injective _ hinj]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨d, hd, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change (opp R d).snd ∈ A
      rw [opp_snd hH]; exact hd.1.2
    · change (opp R d).fst ∈ nbr H A
      rw [opp_fst]; exact hd.2
    · rw [next_opp_symm hH]; exact hd.1.1
  have h3 : {d ∈ dts H A (nbr H A) | (R.next d).snd ∉ nbr H A}.ncard +
      {d ∈ dts H A (nbr H A) | (R.next d).snd ∈ nbr H A}.ncard = (dts H (nbr H A) A).ncard := by
    rw [dts_comm H (nbr H A) A, ← Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
    · congr 1
      ext d
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      tauto
    · rw [Set.disjoint_left]
      exact fun d h1 h2 => h1.2 h2.2
  omega

/-- An edge of `A` is opposite to at most one vertex of `S`. -/
theorem opp_ne {A : Set V} (hA : IsLeaf H A) {d e : H.Dart} (hd : d ∈ stays R A) (he : e ∈ stays R A) :
    opp R d ≠ (opp R e).symm := by
  obtain ⟨hS, _, B, hAB, hU, _, hnB, _⟩ := leaf_data hH hA
  intro h
  have h1 : (R.next d).snd = e.snd := by
    rw [← opp_fst, h]; exact opp_snd hH e
  have h2 : (R.next e).snd = d.snd := by
    rw [← opp_fst, ← opp_snd hH d, h]; rfl
  obtain ⟨⟨s, x⟩, hsx⟩ := d
  obtain ⟨⟨s', z⟩, hsz⟩ := e
  change (R.next _).snd = z at h1
  change (R.next _).snd = x at h2
  have hs : s ∈ nbr H A := hd.1.1
  have hs' : s' ∈ nbr H A := he.1.1
  have hx : x ∈ A := hd.1.2
  have hz : z ∈ A := he.1.2
  have hsx' : H.Adj s x := hsx
  have hsz' : H.Adj s' z := hsz
  -- the dart that follows, for a dart given by its two ends
  have hnext : ∀ {a b c : V} (hab : H.Adj a b) (hac : H.Adj a c),
      (R.next ⟨(a, b), hab⟩).snd = c → R.next ⟨(a, b), hab⟩ = ⟨(a, c), hac⟩ := by
    intro a b c hab hac h
    exact SimpleGraph.Dart.ext _ _ (Prod.ext (R.fst_next _) h)
  have hxz : H.Adj x z := by
    have := adj_next hH ⟨(s, x), hsx⟩
    rw [h1] at this; exact this
  by_cases hss : s = s'
  · subst hss
    obtain ⟨t, ht, hne⟩ := Set.exists_ne_of_one_lt_ncard (s := nbr H A) (by rw [hS.1]; norm_num) s
    have : t ∈ ({x, z} : Set V) := by
      refine closed_nbrs R hsx' (by simp) ?_ (hS.2.1 s hs t ht hne.symm)
      rintro ⟨⟨a, b⟩, hab⟩ rfl hq
      rcases hq with hq | hq
      · change b = x at hq
        subst hq; right; exact h1
      · change b = z at hq
        subst hq; left; exact h2
    rcases this with rfl | rfl
    · exact ht.1 hx
    · exact ht.1 hz
  · have hadj : H.Adj s s' := hS.2.1 s hs s' hs' hss
    have hsz0 : H.Adj s z := by
      have := (R.next ⟨(s, x), hsx⟩).adj
      rw [R.fst_next, h1] at this; exact this
    have hs'x : H.Adj s' x := by
      have := (R.next ⟨(s', z), hsz⟩).adj
      rw [R.fst_next, h2] at this; exact this
    -- a triangle with a vertex in `A` does not separate
    have hcon : ∀ y ∈ A, H.Adj s y → H.Adj s' y → (H.induce ({s, y, s'} : Set V)ᶜ).Connected := by
      intro y hy hsy hs'y
      by_contra hn
      have hsep : IsSeparatingTriangle H {s, y, s'} := by
        refine ⟨Set.ncard_eq_three.2 ⟨s, y, s', hsy.ne, hss, hs'y.ne.symm, rfl⟩, ?_, hn⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        have := hsy.symm
        have := hs'y.symm
        have := hadj.symm
        rintro u (rfl | rfl | rfl) v (rfl | rfl | rfl) huv <;>
          first | exact absurd rfl huv | assumption
      by_cases heq : ({s, y, s'} : Set V) = nbr H A
      · have : y ∈ nbr H A := by rw [← heq]; simp
        exact this.1 hy
      · exact Set.disjoint_left.1 (sep_disjoint_leaf hH hA hsep heq) (by simp) hy
    have hxs' : x ≠ s' := by rintro rfl; exact hs'.1 hx
    have hzs' : z ≠ s' := by rintro rfl; exact hs'.1 hz
    have f1 := face_next hH hsx' hadj hs'x.symm (hcon x hx hsx' hs'x)
    have f2 := face_next hH hsz0 hadj hsz'.symm (hcon z hz hsz0 hsz')
    have g1 : (R.next ⟨(s, s'), hadj⟩).snd = x := by
      rcases f1 with f | f
      · rw [f] at h1; exact absurd h1.symm hzs'
      · rw [f]
    have g2 : (R.next ⟨(s, z), hsz0⟩).snd = s' := by
      rcases f2 with f | f
      · rw [f]
      · rw [f] at g1; exact absurd g1.symm hxz.ne
    -- so `s` has the neighbors `x`, `z`, `s'` only, but it has one in `B`
    have hsB : s ∈ nbr H B := by rw [hnB]; exact hs
    obtain ⟨_, b, hb, hsb⟩ := hsB
    have hbS : b ∉ nbr H A := by
      have : b ∈ A ∪ B := Or.inr hb
      rw [hU] at this; exact this
    have : b ∈ ({x, z, s'} : Set V) := by
      refine closed_nbrs R hsx' (by simp) ?_ hsb.symm
      rintro ⟨⟨a, c⟩, hac⟩ rfl hq
      rcases hq with hq | hq | hq
      · change c = x at hq
        subst hq; right; left; exact h1
      · change c = z at hq
        subst hq; right; right; exact g2
      · change c = s' at hq
        subst hq; left; exact g1
    rcases this with rfl | rfl | rfl
    · exact Set.disjoint_left.1 hAB hx hb
    · exact Set.disjoint_left.1 hAB hz hb
    · exact hbS hs'

theorem two_stays {A : Set V} (hA : IsLeaf H A) :
    2 * (stays R A).ncard ≤ (dts H (outer H A) (outer H A)).ncard := by
  have hsub : opp R '' stays R A ∪ (fun d => (opp R d).symm) '' stays R A ⊆
      dts H (outer H A) (outer H A) := by
    have h : ∀ d ∈ stays R A, opp R d ∈ dts H (outer H A) (outer H A) := by
      intro d hd
      refine ⟨?_, ?_⟩
      · rw [opp_fst]
        refine ⟨hd.2, d.fst, hd.1.1, ?_⟩
        have := (R.next d).adj.symm
        rwa [R.fst_next] at this
      · rw [opp_snd hH]
        exact ⟨hd.1.2, d.fst, hd.1.1, d.adj.symm⟩
    rintro _ (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩)
    · exact h d hd
    · exact ⟨(h d hd).2, (h d hd).1⟩
  have hinj : Function.Injective fun d : H.Dart => (opp R d).symm := fun d e h =>
    opp_injective hH (SimpleGraph.Dart.symm_involutive.injective h)
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (opp_injective hH), Set.ncard_image_of_injective _ hinj] at hle
  · omega
  · rw [Set.disjoint_left]
    rintro _ ⟨d, hd, rfl⟩ ⟨e, he, h⟩
    exact opp_ne hH hA hd he h.symm

/-- Lemma 3.2 of the paper. -/
theorem leaf_nine {A : Set V} (hA : IsLeaf H A) (hd : ∀ v ∈ A, 5 ≤ (H.neighborSet v).ncard) :
    9 ≤ A.ncard := by
  have hS := (leaf_data hH hA).1
  have hdj : Disjoint A (nbr H A) := disj_nbr A
  -- the parts `W` and `P` of `A`
  have hWA : outer H A ⊆ A := fun v hv => hv.1
  have hPW : A = (A \ outer H A) ∪ outer H A := (Set.sdiff_union_of_subset hWA).symm
  have hPWd : Disjoint (A \ outer H A) (outer H A) := Set.disjoint_sdiff_left
  have hcard : A.ncard = (A \ outer H A).ncard + (outer H A).ncard := by
    conv_lhs => rw [hPW]
    exact Set.ncard_union_eq hPWd (Set.toFinite _) (Set.toFinite _)
  have hAA : (dts H A A).ncard = (dts H (A \ outer H A) (A \ outer H A)).ncard +
      2 * (dts H (A \ outer H A) (outer H A)).ncard + (dts H (outer H A) (outer H A)).ncard := by
    rw [← dts_union_self H hPWd, ← hPW]
  -- the four numbers of the first count
  have h1 := three_exits hH hS
  have h2 := exits_add_stays hH A
  have h3 := outer_add_exits hH hS.1 hd
  have h4 := two_stays hH hA
  -- edges within `A ∪ S`
  have h5 : (dts H A A).ncard + 2 * (dts H (nbr H A) A).ncard + 18 ≤ 6 * (A.ncard + 3) := by
    have hc : (A ∪ nbr H A).ncard = A.ncard + 3 := by
      rw [Set.ncard_union_eq hdj (Set.toFinite _) (Set.toFinite _), hS.1]
    have e1 := edges_le hH (Y := A ∪ nbr H A) (by omega)
    have e2 := dts_le_edges H (A ∪ nbr H A)
    have e3 := dts_union_self H hdj
    rw [dts_comm H A (nbr H A)] at e3
    have e4 : 2 * (nbr H A).ncard ≤ (dts H (nbr H A) (nbr H A)).ncard := by
      refine le_dts H fun v hv => ?_
      have hv' := Set.ncard_sdiff_singleton_add_one hv (Set.toFinite _)
      have : (nbr H A \ {v}).ncard ≤ (H.neighborSet v ∩ nbr H A).ncard :=
        Set.ncard_le_ncard (fun u hu => ⟨hS.2.1 v hv u hu.1 fun h => hu.2 h.symm, hu.1⟩)
          (Set.toFinite _)
      have := hS.1
      omega
    have := hS.1
    omega
  -- degrees in `A`
  have h6 : 5 * A.ncard ≤ (dts H A A).ncard + (dts H (nbr H A) A).ncard := by
    rw [dts_comm H (nbr H A) A, ← dts_union_right H _ hdj]
    refine le_dts H fun v hv => (hd v hv).trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
    exact fun u hu => ⟨hu, mem_or_nbr hv hu⟩
  -- degrees in `P`
  have h7 : 5 * (A \ outer H A).ncard ≤ (dts H (A \ outer H A) (A \ outer H A)).ncard +
      (dts H (A \ outer H A) (outer H A)).ncard := by
    rw [← dts_union_right H _ hPWd, ← hPW]
    refine le_dts H fun v hv => (hd v hv.1).trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
    intro u hu
    refine ⟨hu, ?_⟩
    rcases mem_or_nbr hv.1 hu with h | h
    · exact h
    · exact absurd ⟨hv.1, u, h, hu⟩ hv.2
  -- edges within `P`
  have h8 : (dts H (A \ outer H A) (A \ outer H A)).ncard + 12 ≤ 6 * (A \ outer H A).ncard := by
    have e1 := edges_le hH (Y := A \ outer H A) (by omega)
    have e2 := dts_le_edges H (A \ outer H A)
    omega
  omega

end PlaneGraph.LeavesProof
