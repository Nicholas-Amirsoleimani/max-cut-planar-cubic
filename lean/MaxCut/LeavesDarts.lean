module

public import MaxCut.LeavesBasic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Leaves: counting darts between two sets, and the darts around a vertex -/

@[expose] public section

namespace PlaneGraph.LeavesProof

section Count
variable {V : Type*} [Finite V] (H : SimpleGraph V)

/-- The darts from `X` to `Y`. -/
def dts (X Y : Set V) : Set H.Dart := {d | d.fst ∈ X ∧ d.snd ∈ Y}

theorem dts_comm (X Y : Set V) : (dts H X Y).ncard = (dts H Y X).ncard := by
  rw [← Set.ncard_image_of_injective (dts H X Y) SimpleGraph.Dart.symm_involutive.injective]
  congr 1
  ext d
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨he.2, he.1⟩
  · intro hd
    exact ⟨d.symm, ⟨hd.2, hd.1⟩, d.symm_symm⟩

theorem dts_union_right (X : Set V) {Y Z : Set V} (h : Disjoint Y Z) :
    (dts H X (Y ∪ Z)).ncard = (dts H X Y).ncard + (dts H X Z).ncard := by
  rw [← Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
  · congr 1
    ext d
    simp only [dts, Set.mem_union, Set.mem_ofPred_eq]
    tauto
  · rw [Set.disjoint_left]
    exact fun d h1 h2 => Set.disjoint_left.1 h h1.2 h2.2

theorem dts_union_left {X Y : Set V} (Z : Set V) (h : Disjoint X Y) :
    (dts H (X ∪ Y) Z).ncard = (dts H X Z).ncard + (dts H Y Z).ncard := by
  rw [dts_comm, dts_union_right H Z h, dts_comm H Z X, dts_comm H Z Y]

theorem dts_le_edges (Y : Set V) :
    (dts H Y Y).ncard ≤ 2 * {e ∈ H.edgeSet | ∀ v ∈ e, v ∈ Y}.ncard := by
  classical
  have := Fintype.ofFinite V
  rw [Set.ncard_eq_toFinset_card' (dts H Y Y),
    Set.ncard_eq_toFinset_card' {e ∈ H.edgeSet | ∀ v ∈ e, v ∈ Y}]
  refine Finset.card_le_mul_card_image_of_maps_to (f := SimpleGraph.Dart.edge) ?_ 2 ?_
  · intro d hd
    simp only [Finset.mem_coe, Set.mem_toFinset] at hd ⊢
    refine ⟨d.edge_mem, ?_⟩
    intro v hv
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact hd.1
    · exact hd.2
  · intro e he
    simp only [Set.mem_toFinset] at he
    rw [← H.dart_edge_fiber_card e he.1]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))

theorem le_dts {X Y : Set V} {k : ℕ} (h : ∀ v ∈ X, k ≤ (H.neighborSet v ∩ Y).ncard) :
    k * X.ncard ≤ (dts H X Y).ncard := by
  classical
  have := Fintype.ofFinite V
  rw [Set.ncard_eq_toFinset_card' (dts H X Y), Set.ncard_eq_toFinset_card' X]
  refine Finset.mul_card_image_le_card_of_maps_to (f := fun d : H.Dart => d.fst) ?_ k ?_
  · intro d hd
    simp only [Finset.mem_coe, Set.mem_toFinset] at hd ⊢
    exact hd.1
  · intro v hv
    simp only [Set.mem_toFinset] at hv
    refine (h v hv).trans ?_
    rw [← Set.ncard_coe_finset]
    refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
      (Set.ncard_image_le (f := fun d : H.Dart => d.snd) (Set.toFinite _))
    rintro u ⟨hu, huY⟩
    refine ⟨⟨(v, u), hu⟩, ?_, rfl⟩
    simp only [Finset.coe_filter, Set.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨⟨hv, huY⟩, trivial⟩

end Count

section Around
variable {V : Type*} [Finite V] {H : SimpleGraph V} {R : Rotation H}

/-- A set of darts that is closed under `next` contains all darts at a vertex or none. -/
theorem closed_next (R : Rotation H) {Q : Set H.Dart} {d e : H.Dart} (hd : d ∈ Q)
    (hQ : ∀ q ∈ Q, R.next q ∈ Q) (h : d.fst = e.fst) : e ∈ Q := by
  obtain ⟨i, rfl⟩ := (R.sameCycle d e h).exists_nat_pow_eq
  clear h
  induction i with
  | zero => simpa using hd
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact hQ _ ih

/-- The same with sets of neighbors. -/
theorem closed_nbrs (R : Rotation H) {s : V} {Q : Set V} {u v : V} (hu : H.Adj s u) (huQ : u ∈ Q)
    (hQ : ∀ d : H.Dart, d.fst = s → d.snd ∈ Q → (R.next d).snd ∈ Q) (hv : H.Adj s v) : v ∈ Q := by
  have : (⟨(s, v), hv⟩ : H.Dart) ∈ {d : H.Dart | d.fst = s ∧ d.snd ∈ Q} :=
    closed_next R (d := ⟨(s, u), hu⟩) ⟨rfl, huQ⟩
      (fun q hq => ⟨(R.fst_next q).trans hq.1, hQ q hq.1 hq.2⟩) rfl
  exact this.2

/-- The dart opposite to the vertex `d.fst` in the face at `d` and `next d`. -/
def opp (R : Rotation H) (d : H.Dart) : H.Dart := R.along (R.next d)

theorem fst_along (d : H.Dart) : (R.along d).fst = d.snd := R.fst_next d.symm

theorem opp_fst (d : H.Dart) : (opp R d).fst = (R.next d).snd := fst_along _

variable (hH : IsTriangulation H R)
include hH

theorem along_opp (d : H.Dart) : R.along (opp R d) = d.symm := by
  have h := along_three hH d.symm
  have h1 : R.along d.symm = R.next d := by rw [Rotation.along, SimpleGraph.Dart.symm_symm]
  rw [h1] at h
  exact h

theorem opp_snd (d : H.Dart) : (opp R d).snd = d.snd := by
  rw [← fst_along (R := R), along_opp hH]; rfl

theorem next_opp_symm (d : H.Dart) : R.next (opp R d).symm = d.symm := along_opp hH d

theorem opp_injective : Function.Injective (opp R) := by
  intro d e h
  have : d.symm = e.symm := by rw [← along_opp hH d, ← along_opp hH e, h]
  exact SimpleGraph.Dart.symm_involutive.injective this

/-- Consecutive neighbors are adjacent. -/
theorem adj_next (d : H.Dart) : H.Adj d.snd (R.next d).snd := by
  have := (opp R d).adj
  rw [opp_fst, opp_snd hH] at this
  exact this.symm

/-- If a triangle does not separate, then two of its vertices are consecutive neighbors of the third. -/
theorem face_next {x y z : V} (hxy : H.Adj x y) (hxz : H.Adj x z) (hyz : H.Adj y z)
    (hc : (H.induce ({x, y, z} : Set V)ᶜ).Connected) :
    R.next ⟨(x, y), hxy⟩ = ⟨(x, z), hxz⟩ ∨ R.next ⟨(x, z), hxz⟩ = ⟨(x, y), hxy⟩ := by
  have h3 : ({x, y, z} : Set V).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨x, y, z, hxy.ne, hxz.ne, hyz.ne, rfl⟩
  have ha : ∀ u ∈ ({x, y, z} : Set V), ∀ v ∈ ({x, y, z} : Set V), u ≠ v → H.Adj u v := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro u (rfl | rfl | rfl) v (rfl | rfl | rfl) huv <;>
      first | exact absurd rfl huv | assumption | (apply SimpleGraph.Adj.symm; assumption)
  obtain ⟨d, hd⟩ := (triangle_face hH h3 ha).1 hc
  have h1 : ∀ d : H.Dart, (R.along (R.along d)).snd = d.fst := fun d => by
    rw [← fst_along (R := R), along_three hH]
  -- turn `d` so that it starts at `x`
  obtain ⟨d', hdx, hd'⟩ : ∃ d' : H.Dart, d'.fst = x ∧
      ({x, y, z} : Set V) = {d'.fst, d'.snd, (R.along d').snd} := by
    have hx : x ∈ ({d.fst, d.snd, (R.along d).snd} : Set V) := by rw [← hd]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx | hx | hx
    · exact ⟨d, hx.symm, hd⟩
    · refine ⟨R.along d, by rw [fst_along, hx], ?_⟩
      rw [hd, h1, fst_along]
      ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · refine ⟨R.along (R.along d), by rw [fst_along, hx], ?_⟩
      rw [hd, h1, along_three hH, fst_along]
      ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hy : y ∈ ({d'.fst, d'.snd, (R.along d').snd} : Set V) := by rw [← hd']; simp
  have hz : z ∈ ({d'.fst, d'.snd, (R.along d').snd} : Set V) := by rw [← hd']; simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hdx] at hy hz
  have key : ∀ {y z : V} (hxy : H.Adj x y) (hxz : H.Adj x z), y = d'.snd → z = (R.along d').snd →
      R.next ⟨(x, z), hxz⟩ = ⟨(x, y), hxy⟩ := by
    intro y z hxy hxz hy hz
    have e1 : (⟨(x, z), hxz⟩ : H.Dart) = (R.along (R.along d')).symm := by
      refine SimpleGraph.Dart.ext _ _ (Prod.ext ?_ ?_)
      · exact hdx.symm.trans (h1 d').symm
      · exact hz.trans (fst_along _).symm
    have e2 : (⟨(x, y), hxy⟩ : H.Dart) = d' :=
      SimpleGraph.Dart.ext _ _ (Prod.ext hdx.symm hy)
    rw [e1, e2]
    exact along_three hH d'
  rcases hy with hy | hy | hy
  · exact absurd hy.symm hxy.ne
  · rcases hz with hz | hz | hz
    · exact absurd hz.symm hxz.ne
    · exact absurd (hy.trans hz.symm) hyz.ne
    · exact Or.inr (key hxy hxz hy hz)
  · rcases hz with hz | hz | hz
    · exact absurd hz.symm hxz.ne
    · exact Or.inl (key hxz hxy hz hy)
    · exact absurd (hy.trans hz.symm) hyz.ne

end Around

end PlaneGraph.LeavesProof
