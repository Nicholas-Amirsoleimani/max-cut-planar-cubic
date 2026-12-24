module

public import MaxCut.CubicDual
public import MaxCut.CubicCut
public import MaxCut.Interface2
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! # Theorem 1.1 of the paper, the lower bound (Section 4) -/

@[expose] public section

namespace PlaneGraph.CubicProof
open SimpleGraph

section
variable {V : Type*} {G : SimpleGraph V} {R : Rotation G} (hs : Simple R)

theorem D_edge_eq_iff (d d' : G.Dart) : (D hs d).edge = (D hs d').edge ↔ d.edge = d'.edge := by
  rw [dart_edge_eq_iff, dart_edge_eq_iff, D_symm, (D_bij hs).1.eq_iff, (D_bij hs).1.eq_iff]

/-- the edges of `G` whose dual edges lie in `A` -/
def undual (A : Set (Sym2 R.faces)) : Set (Sym2 V) := {e | ∃ d : G.Dart, d.edge = e ∧ (D hs d).edge ∈ A}

theorem mem_undual (A : Set (Sym2 R.faces)) (d : G.Dart) :
    d.edge ∈ undual hs A ↔ (D hs d).edge ∈ A := by
  constructor
  · rintro ⟨d', h, h'⟩
    rw [(D_edge_eq_iff hs d d').2 h.symm]
    exact h'
  · intro h
    exact ⟨d, rfl, h⟩

theorem undual_ncard_le [Finite V] (A : Set (Sym2 R.faces)) : (undual hs A).ncard ≤ A.ncard := by
  classical
  have : Finite R.faces := Set.toFinite _
  by_cases hn : Nonempty G.Dart
  · have h : ∀ e, e ∈ undual hs A → ∃ d : G.Dart, d.edge = e ∧ (D hs d).edge ∈ A := fun _ h => h
    choose! c hc using h
    refine Set.ncard_le_ncard_of_injOn (fun e => (D hs (c e)).edge) (fun e he => (hc e he).2) ?_
      (Set.toFinite _)
    intro e he e' he' hee
    rw [← (hc e he).1, ← (hc e' he').1]
    exact (D_edge_eq_iff hs _ _).1 hee
  · have h : undual hs A = ∅ := by
      ext e
      constructor
      · rintro ⟨d, _⟩
        exact (hn ⟨d⟩).elim
      · exact fun h => h.elim
    rw [h, Set.ncard_empty]
    exact Nat.zero_le _

/-- The set of all vertices of odd degree of the dual graph. -/
def oddFaces (R : Rotation G) : Set R.faces := {f | Odd ((dual R).neighborSet f).ncard}

theorem oddFaces_even [Finite V] : Even (oddFaces R).ncard := by
  classical
  have : Finite R.faces := Set.toFinite _
  have := Fintype.ofFinite R.faces
  have h := even_card_odd_degree_vertices (G := dual R)
  have h1 : (oddFaces R) = ↑(Finset.univ.filter fun v => Odd ((dual R).degree v)) := by
    ext f
    simp only [oddFaces, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
    rw [Set.ncard_eq_toFinset_card']
    rfl
  rw [h1, Set.ncard_coe_finset]
  exact h

/-- The edges outside a join (in the dual graph) for the faces of odd length form a bipartite graph. -/
theorem colorable_of_join [Finite V] (hG : G.Connected) (hR : R.IsPlane) (A : Set (Sym2 R.faces))
    (hA : IsJoin (dual R) (oddFaces R) A) : (G.deleteEdges (undual hs A)).Colorable 2 := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨g, hg⟩ := cut_of_even R hG hR (fun e => if e ∈ undual hs A then 0 else 1) (by
    intro f
    obtain ⟨d₀, rfl⟩ := F_surj R f
    have h1 := hA.2 (F R d₀)
    rw [ncard_at hs d₀ A hA.1] at h1
    change Odd ((dual R).neighborSet (F R d₀)).ncard ↔ _ at h1
    rw [ncard_nbr hs] at h1
    have h2 : {d ∈ R.face d₀ | (D hs d).edge ∈ A}.ncard +
        {d ∈ R.face d₀ | ¬ (D hs d).edge ∈ A}.ncard = (R.face d₀).ncard := by
      rw [← Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _)]
      · congr 1
        ext d
        by_cases h : (D hs d).edge ∈ A <;> simp [h]
      · rw [Set.disjoint_left]
        rintro d ⟨_, h⟩ ⟨_, h'⟩
        exact h' h
    have h3 : Even {d ∈ R.face d₀ | ¬ (D hs d).edge ∈ A}.ncard := by
      rw [← h2, Nat.odd_add] at h1
      by_contra h4
      by_cases h5 : Odd {d ∈ R.face d₀ | (D hs d).edge ∈ A}.ncard
      · exact h4 ((h1.2 h5).1 h5)
      · exact h5 (h1.1 ⟨fun h => (h5 h).elim, fun h => (h4 h).elim⟩)
    have h4 : ∀ d : G.Dart, (if R.face d = F R d₀ then
        (if d.edge ∈ undual hs A then (0 : ZMod 2) else 1) else 0) =
        if d ∈ {d ∈ R.face d₀ | ¬ (D hs d).edge ∈ A} then 1 else 0 := by
      intro d
      have h5 : (R.face d = F R d₀) ↔ d ∈ R.face d₀ := by
        change R.face d = R.face d₀ ↔ _
        rw [eq_comm, face_eq_iff]
      by_cases h6 : d ∈ R.face d₀ <;> by_cases h7 : (D hs d).edge ∈ A <;>
        simp [h5, h6, h7, mem_undual]
    have h5 : ∀ d : G.Dart, (if R.face d = F R d₀ then
        (if d.edge ∈ undual hs A then (0 : ZMod 2) else 1) else 0) =
        if d ∈ {d ∈ R.face d₀ | ¬ (D hs d).edge ∈ A}.toFinset then 1 else 0 := by
      intro d
      rw [h4 d]
      simp only [Set.mem_toFinset]
    refine (Finset.sum_congr rfl fun d _ => ?_).trans
      (?_ : ∑ d : G.Dart, (if d ∈ {d ∈ R.face d₀ | ¬ (D hs d).edge ∈ A}.toFinset
        then (1 : ZMod 2) else 0) = 0)
    · rw [← h5 d]
    · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
        ← Set.ncard_eq_toFinset_card']
      exact (ZMod.natCast_eq_zero_iff_even).2 h3)
  have hcol : (G.deleteEdges (undual hs A)).Coloring (ZMod 2) := Coloring.mk g (by
    intro x y hxy hgxy
    rw [deleteEdges_adj] at hxy
    have h := hg ⟨(x, y), hxy.1⟩
    have h1 : (⟨(x, y), hxy.1⟩ : G.Dart).edge ∉ undual hs A := hxy.2
    rw [ite_eq_right h1] at h
    change g x + g y = 1 at h
    rw [hgxy, CharTwo.add_self_eq_zero] at h
    exact zero_ne_one h)
  have := hcol.colorable
  rwa [ZMod.card] at this

/-- The arithmetic of Section 4 of the paper. -/
theorem join_size [Finite V] (ht : G.CliqueFree 3) (hH : IsTriangulation (dual R) (dualRot hs))
    (hN : 2 * Nat.card R.faces = Nat.card V + 4) :
    ∃ A, IsJoin (dual R) (oddFaces R) A ∧
      (4 * A.ncard ≤ Nat.card V + 4 ∨ 19 * A.ncard ≤ 5 * Nat.card V) := by
  have : Finite R.faces := Set.toFinite _
  obtain ⟨A, hA, hb⟩ := join_bound hH (oddFaces R) oddFaces_even
  refine ⟨A, hA, ?_⟩
  have hfin : {K | IsLeaf (dual R) K ∧ K ⊆ oddFaces R}.Finite := Set.toFinite _
  have h1 : leavesIn (dual R) (oddFaces R) = hfin.toFinset.card := Set.ncard_eq_toFinset_card _ hfin
  have h2 := leaves_room hH hfin.toFinset (fun K hK => ((Set.Finite.mem_toFinset hfin).1 hK).1)
  have h3 : hfin.toFinset.card * 9 ≤ ∑ K ∈ hfin.toFinset, K.ncard := by
    rw [← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun K hK => ?_
    obtain ⟨hK1, hK2⟩ := (Set.Finite.mem_toFinset hfin).1 hK
    refine leaf_nine hH hK1 fun f hf => ?_
    have h4 : Odd ((dual R).neighborSet f).ncard := hK2 hf
    obtain ⟨d, rfl⟩ := F_surj R f
    rw [ncard_nbr hs] at h4 ⊢
    obtain ⟨h5, h6⟩ := face_ncard_ne R ht d
    obtain ⟨k, hk⟩ := h4
    omega
  omega

end

/-- **Large bipartite subgraphs** (Theorem 1.1 of the paper, lower bound). -/
theorem bipartite_subgraph {V : Type} [Fintype V] (G : SimpleGraph V)
    (hc : ThreeConnected G) (hd : ∀ v, (G.neighborSet v).ncard = 3)
    (hp : IsConnectedPlanar G) (ht : G.CliqueFree 3) :
    ∃ B ≤ G, B.Colorable 2 ∧
      min (5 / 4 * (Fintype.card V : ℚ) - 1) (47 / 38 * (Fintype.card V : ℚ)) ≤ B.edgeSet.ncard := by
  obtain ⟨hG, R, hR⟩ := hp
  have hs := simple R hc hd hG hR
  obtain ⟨hH, hN⟩ := dual_triangulation hs hc.1 hd hG hR
  obtain ⟨A, hA, hb⟩ := join_size hs ht hH hN
  refine ⟨G.deleteEdges (undual hs A), deleteEdges_le _, colorable_of_join hs hG hR A hA, ?_⟩
  have h1 := undual_ncard_le hs A
  have h2 := cubic_edges hd
  have h3 : G.edgeSet.ncard ≤ (G.deleteEdges (undual hs A)).edgeSet.ncard + (undual hs A).ncard := by
    rw [edgeSet_deleteEdges]
    exact Set.ncard_le_ncard_sdiff_add_ncard _ _ (Set.toFinite _)
  rw [Nat.card_eq_fintype_card] at hb h2
  rcases hb with hb | hb
  · refine (min_le_left _ _).trans ?_
    have h4 : 5 * Fintype.card V ≤ 4 * (G.deleteEdges (undual hs A)).edgeSet.ncard + 4 := by omega
    have h5 : (5 * Fintype.card V : ℚ) ≤ 4 * (G.deleteEdges (undual hs A)).edgeSet.ncard + 4 := by
      exact_mod_cast h4
    linarith
  · refine (min_le_right _ _).trans ?_
    have h4 : 47 * Fintype.card V ≤ 38 * (G.deleteEdges (undual hs A)).edgeSet.ncard := by omega
    have h5 : (47 * Fintype.card V : ℚ) ≤ 38 * (G.deleteEdges (undual hs A)).edgeSet.ncard := by
      exact_mod_cast h4
    linarith

end PlaneGraph.CubicProof
