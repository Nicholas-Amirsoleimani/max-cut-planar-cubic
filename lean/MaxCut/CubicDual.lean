module

public import MaxCut.CubicFace

/-! # The dual graph of a 3-connected cubic plane graph is a triangulation -/

@[expose] public section

namespace PlaneGraph.CubicProof
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} (R : Rotation G)

/-- the face to which a dart belongs, as an element of the set of faces -/
def F (d : G.Dart) : R.faces := ⟨R.face d, d, rfl⟩

theorem F_eq_iff {d e : G.Dart} : F R d = F R e ↔ R.face d = R.face e := Subtype.ext_iff

theorem F_along [Finite V] (d : G.Dart) : F R (R.along d) = F R d := Subtype.ext (face_along R d)

theorem F_surj (f : R.faces) : ∃ d, F R d = f := by
  obtain ⟨_, d, rfl⟩ := f
  exact ⟨d, rfl⟩

/-- The dual graph: its vertices are the faces; two faces are adjacent if they share an edge. -/
def dual : SimpleGraph R.faces where
  Adj f f' := f ≠ f' ∧ ∃ d, F R d = f ∧ F R d.symm = f'
  symm := ⟨by
    rintro f f' ⟨h, d, rfl, rfl⟩
    exact ⟨h.symm, d.symm, rfl, by rw [Dart.symm_symm]⟩⟩
  loopless := ⟨fun f h => h.1 rfl⟩

/-- What is needed of `G`: the dual graph has no loops and no parallel edges. -/
structure Simple : Prop where
  ne : ∀ d, F R d ≠ F R d.symm
  inj : ∀ d d', F R d = F R d' → F R d.symm = F R d'.symm → d = d'

theorem simple [Finite V] (hc : ThreeConnected G) (hd : ∀ v, (G.neighborSet v).ncard = 3)
    (hG : G.Connected) (hR : R.IsPlane) : Simple R where
  ne d h := face_ne R hc hd hG hR d (Subtype.ext_iff.1 h)
  inj d d' h h' := dart_eq R hc hd hG hR d d' (Subtype.ext_iff.1 h) (Subtype.ext_iff.1 h')

variable {R} (hs : Simple R)

/-- the dual of a dart -/
def D (d : G.Dart) : (dual R).Dart := ⟨(F R d, F R d.symm), hs.ne d, d, rfl, rfl⟩

theorem D_bij : Function.Bijective (D hs) := by
  constructor
  · intro d d' h
    have h1 := congrArg Dart.toProd h
    exact hs.inj d d' (congrArg Prod.fst h1) (congrArg Prod.snd h1)
  · rintro ⟨⟨f, f'⟩, h, d, h1, h2⟩
    exact ⟨d, Dart.ext _ _ (Prod.ext h1 h2)⟩

theorem D_symm (d : G.Dart) : (D hs d).symm = D hs d.symm := by
  apply Dart.ext
  refine Prod.ext rfl ?_
  change F R d = F R d.symm.symm
  rw [Dart.symm_symm]

/-- `D` as an equivalence -/
noncomputable def De : G.Dart ≃ (dual R).Dart := Equiv.ofBijective _ (D_bij hs)

theorem De_symm_D (d : G.Dart) : (De hs).symm (D hs d) = d := (De hs).symm_apply_apply d

/-- The rotation system of the dual graph: around a face in the order of its boundary walk. -/
noncomputable def dualRot [Finite V] : Rotation (dual R) where
  next := (De hs).symm.trans ((phi R).trans (De hs))
  fst_next d := by
    obtain ⟨d, rfl⟩ := (D_bij hs).2 d
    change F R (phi R ((De hs).symm (D hs d))) = F R d
    rw [De_symm_D]
    exact F_along R d
  sameCycle d e h := by
    obtain ⟨d, rfl⟩ := (D_bij hs).2 d
    obtain ⟨e, rfl⟩ := (D_bij hs).2 e
    have h1 : e ∈ R.face d := (face_eq_iff R).1 (Subtype.ext_iff.1 h)
    obtain ⟨k, rfl⟩ := h1
    refine ⟨k, ?_⟩
    rw [zpow_natCast]
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (Subtype.ext ((face_eq_iff R).2 ⟨k, rfl⟩)),
        Function.iterate_succ_apply']
      change De hs (phi R ((De hs).symm (D hs _))) = _
      rw [De_symm_D]
      rfl

theorem dualRot_next [Finite V] (d : G.Dart) : (dualRot hs).next (D hs d) = D hs (R.along d) := by
  change De hs (phi R ((De hs).symm (D hs _))) = _
  rw [De_symm_D]
  rfl

theorem dualRot_along [Finite V] (d : G.Dart) : (dualRot hs).along (D hs d) = D hs (R.next d) := by
  rw [Rotation.along, D_symm, dualRot_next, Rotation.along, Dart.symm_symm]

/-- the faces of the dual graph correspond to the vertices of `G` -/
theorem dualRot_face [Finite V] (d : G.Dart) :
    (dualRot hs).face (D hs d) = D hs '' {e | e.fst = d.fst} := by
  have hit : ∀ k : ℕ, (dualRot hs).along^[k] (D hs d) = D hs (((R.next) ^ k) d) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, dualRot_along, pow_succ', Equiv.Perm.mul_apply]
  have hfst : ∀ k : ℕ, (((R.next) ^ k) d).fst = d.fst := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, R.fst_next, ih]
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨_, hfst k, (hit k).symm⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨k, hk⟩ := (R.sameCycle d e (show e.fst = d.fst from he).symm).exists_nat_pow_eq
    exact ⟨k, by rw [hit, hk]⟩

include hs in
/-- the edges of the dual graph correspond to the edges of `G` -/
theorem dual_edges [Finite V] : (dual R).edgeSet.ncard = G.edgeSet.ncard := by
  classical
  have := Fintype.ofFinite V
  have : Finite R.faces := Set.toFinite _
  have := Fintype.ofFinite R.faces
  have h1 := dart_card_eq_twice_card_edges (G := G)
  have h2 := dart_card_eq_twice_card_edges (G := dual R)
  have h3 : Fintype.card G.Dart = Fintype.card (dual R).Dart := Fintype.card_congr (De hs)
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  change (dual R).edgeFinset.card = G.edgeFinset.card
  omega

/-- twice the number of edges of a cubic graph is three times the number of vertices -/
theorem cubic_edges [Finite V] (hd : ∀ v, (G.neighborSet v).ncard = 3) :
    2 * G.edgeSet.ncard = 3 * Nat.card V := by
  classical
  have := Fintype.ofFinite V
  have h1 := sum_degrees_eq_twice_card_edges G
  have h2 : ∀ v, G.degree v = 3 := by
    intro v
    rw [← hd v, Set.ncard_eq_toFinset_card']
    rfl
  rw [Finset.sum_congr rfl fun v _ => h2 v, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
  rw [Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card]
  change 2 * G.edgeFinset.card = _
  omega

theorem dual_connected [Finite V] (hG : G.Connected) (hR : R.IsPlane) : (dual R).Connected := by
  obtain ⟨h1, ⟨q⟩⟩ := Nat.card_eq_one_iff_unique.1 (dual_quot R hG hR)
  obtain ⟨f₀, _⟩ := Quot.exists_rep q
  have : Nonempty R.faces := ⟨f₀⟩
  refine ⟨fun f f' => ?_⟩
  have h2 : ∀ f f', R.dualRel ∅ f f' →
      (dual R).connectedComponentMk f = (dual R).connectedComponentMk f' := by
    rintro f f' ⟨d, _, h1, h2⟩
    apply ConnectedComponent.sound
    have h3 : F R d = f := Subtype.ext h1
    have h4 : F R d.symm = f' := Subtype.ext h2
    by_cases h : f = f'
    · rw [h]
    · exact Adj.reachable ⟨h, d, h3, h4⟩
  exact ConnectedComponent.exact
    (congrArg (Quot.lift _ h2) (h1.elim (Quot.mk _ f) (Quot.mk _ f')))

theorem dual_triangulation [Finite V] (hV : 3 < Nat.card V)
    (hd : ∀ v, (G.neighborSet v).ncard = 3) (hG : G.Connected) (hR : R.IsPlane) :
    IsTriangulation (dual R) (dualRot hs) ∧ 2 * Nat.card R.faces = Nat.card V + 4 := by
  have hE := cubic_edges hd
  have h4 : Nat.card V + R.faces.ncard = G.edgeSet.ncard + 2 := hR
  have h5 : Nat.card R.faces = R.faces.ncard := rfl
  have hout : ∀ v, ∃ d : G.Dart, d.fst = v := by
    intro v
    have h := hd v
    obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (s := G.neighborSet v) (by omega)
    exact ⟨⟨(v, w), hw⟩, rfl⟩
  refine ⟨⟨dual_connected hG hR, ?_, by omega, ?_⟩, by omega⟩
  · have h6 : (dualRot hs).faces = Set.range fun v : V => D hs '' {e | e.fst = v} := by
      ext S
      constructor
      · rintro ⟨d, rfl⟩
        obtain ⟨d, rfl⟩ := (D_bij hs).2 d
        exact ⟨d.fst, (dualRot_face hs d).symm⟩
      · rintro ⟨v, rfl⟩
        obtain ⟨d, rfl⟩ := hout v
        exact ⟨D hs d, dualRot_face hs d⟩
    have h7 : (dualRot hs).faces.ncard = Nat.card V := by
      rw [h6, Set.ncard_range_of_injective]
      intro v w hvw
      obtain ⟨d, rfl⟩ := hout v
      have h8 : {e : G.Dart | e.fst = d.fst} = {e : G.Dart | e.fst = w} :=
        (D_bij hs).1.image_injective hvw
      exact (Set.ext_iff.1 h8 d).1 rfl
    change Nat.card R.faces + (dualRot hs).faces.ncard = (dual R).edgeSet.ncard + 2
    rw [h7, dual_edges hs]
    omega
  · intro d
    obtain ⟨d, rfl⟩ := (D_bij hs).2 d
    rw [dualRot_face, Set.ncard_image_of_injective _ (D_bij hs).1, ncard_darts_from, hd]

/-- the edges of the dual graph at a face `f` that lie in a set `A` correspond to darts of `f` -/
theorem ncard_at [Finite V] (d₀ : G.Dart) (A : Set (Sym2 R.faces)) (hA : A ⊆ (dual R).edgeSet) :
    {e ∈ A | F R d₀ ∈ e}.ncard = {d ∈ R.face d₀ | (D hs d).edge ∈ A}.ncard := by
  symm
  refine Set.ncard_congr (fun d _ => (D hs d).edge) ?_ ?_ ?_
  · rintro d ⟨hd, hdA⟩
    refine ⟨hdA, ?_⟩
    rw [show F R d₀ = F R d from Subtype.ext ((face_eq_iff R).2 hd)]
    exact Sym2.mem_mk_left _ _
  · rintro d d' ⟨hd, _⟩ ⟨hd', _⟩ h
    rcases (dart_edge_eq_iff _ _).1 h with h | h
    · exact (D_bij hs).1 h
    · rw [D_symm] at h
      have h1 := (D_bij hs).1 h
      exfalso
      have h2 : R.face d₀ = R.face d := (face_eq_iff R).2 hd
      have h3 : R.face d₀ = R.face d' := (face_eq_iff R).2 hd'
      rw [h1] at h2
      exact hs.ne d' (Subtype.ext (h3.symm.trans h2))
  · rintro e ⟨he, hf⟩
    have he' := hA he
    induction e using Sym2.ind with
    | mk x y =>
      rcases Sym2.mem_iff.1 hf with h | h
      · obtain ⟨d, hd⟩ := (D_bij hs).2 ⟨(x, y), he'⟩
        have h1 : (D hs d).edge = s(x, y) := by rw [hd]; rfl
        have h2 : F R d = x := congrArg (fun z : (dual R).Dart => z.fst) hd
        exact ⟨d, ⟨(face_eq_iff R).1 (Subtype.ext_iff.1 (h.trans h2.symm)), by rw [h1]; exact he⟩, h1⟩
      · obtain ⟨d, hd⟩ := (D_bij hs).2 ⟨(y, x), (dual R).adj_symm he'⟩
        have h1 : (D hs d).edge = s(x, y) := by rw [hd]; exact Sym2.eq_swap
        have h2 : F R d = y := congrArg (fun z : (dual R).Dart => z.fst) hd
        exact ⟨d, ⟨(face_eq_iff R).1 (Subtype.ext_iff.1 (h.trans h2.symm)), by rw [h1]; exact he⟩, h1⟩

include hs in
/-- the degree of a face in the dual graph is the number of its darts -/
theorem ncard_nbr [Finite V] (d₀ : G.Dart) :
    ((dual R).neighborSet (F R d₀)).ncard = (R.face d₀).ncard := by
  rw [← ncard_darts_from]
  have h : {d : (dual R).Dart | d.fst = F R d₀} = D hs '' R.face d₀ := by
    ext x
    obtain ⟨d, rfl⟩ := (D_bij hs).2 x
    rw [(D_bij hs).1.mem_set_image]
    change F R d = F R d₀ ↔ _
    rw [F_eq_iff, eq_comm, face_eq_iff]
  rw [h, Set.ncard_image_of_injective _ (D_bij hs).1]

end PlaneGraph.CubicProof
