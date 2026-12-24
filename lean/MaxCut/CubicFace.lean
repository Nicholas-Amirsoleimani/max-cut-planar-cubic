module

public import MaxCut.Interface1
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Tactic.Linarith

/-! # Faces of a 3-connected cubic plane graph

Two darts with the same face on the left and the same face on the right are equal, no edge has the same
face on both sides, and a face of a triangle-free graph has at least four darts. -/

@[expose] public section

namespace PlaneGraph.CubicProof
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} (R : Rotation G)

/-- reversing a dart, as a permutation -/
def symmPerm : Equiv.Perm G.Dart := ⟨Dart.symm, Dart.symm, Dart.symm_symm, Dart.symm_symm⟩

/-- `along` as a permutation -/
def phi : Equiv.Perm G.Dart := symmPerm.trans R.next

theorem phi_apply (d : G.Dart) : phi R d = R.along d := rfl

theorem phi_pow (d : G.Dart) (k : ℕ) : ((phi R) ^ k) d = R.along^[k] d := by
  rw [Equiv.Perm.coe_pow]; rfl

theorem mem_face_iff [Finite V] {d e : G.Dart} : e ∈ R.face d ↔ (phi R).SameCycle d e := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by rw [zpow_natCast, phi_pow]⟩
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact ⟨k, by rw [← phi_pow]; exact hk⟩

theorem self_mem_face (d : G.Dart) : d ∈ R.face d := ⟨0, rfl⟩

theorem face_eq_iff [Finite V] {d e : G.Dart} : R.face d = R.face e ↔ e ∈ R.face d := by
  constructor
  · intro h; rw [h]; exact self_mem_face R e
  · intro h
    rw [mem_face_iff] at h
    ext x
    rw [mem_face_iff, mem_face_iff]
    exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩

theorem face_along [Finite V] (d : G.Dart) : R.face (R.along d) = R.face d :=
  ((face_eq_iff R).2 ⟨1, rfl⟩).symm

theorem fst_along (d : G.Dart) : (R.along d).fst = d.snd := R.fst_next d.symm

/-- the darts that leave `v` correspond to the neighbors of `v` -/
theorem ncard_darts_from (v : V) : {d : G.Dart | d.fst = v}.ncard = (G.neighborSet v).ncard := by
  have h : (fun d : G.Dart => d.snd) '' {d : G.Dart | d.fst = v} = G.neighborSet v := by
    ext w
    constructor
    · rintro ⟨d, hd, rfl⟩
      have := d.adj
      rw [show d.fst = v from hd] at this
      exact this
    · intro hw
      exact ⟨⟨(v, w), hw⟩, rfl, rfl⟩
  rw [← h, Set.InjOn.ncard_image]
  intro d hd e he hde
  apply Dart.ext
  exact Prod.ext ((show d.fst = v from hd).trans (show e.fst = v from he).symm) hde

/-- After deleting two edges a 3-connected cubic graph is still connected. -/
theorem exists_out [Finite V] (hd : ∀ v, (G.neighborSet v).ncard = 3) (d d' : G.Dart) :
    ∃ w, G.Adj d.fst w ∧ w ≠ d.fst ∧ w ≠ d'.fst ∧ s(d.fst, w) ≠ d.edge ∧ s(d.fst, w) ≠ d'.edge := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, x = if d.fst = d'.fst then d'.snd else d'.fst := ⟨_, rfl⟩
  have h2 : ({d.snd, x} : Set V).ncard < (G.neighborSet d.fst).ncard := by
    have := Set.ncard_insert_le d.snd {x}
    rw [Set.ncard_singleton] at this
    rw [hd]; omega
  obtain ⟨w, hw, hw'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard h2 (Set.toFinite _)
  have hw1 : w ≠ d.snd := fun h => hw' (by simp [h])
  have hw2 : w ≠ x := fun h => hw' (by simp [h])
  have hadj : G.Adj d.fst w := hw
  refine ⟨w, hadj, hadj.ne', ?_, ?_, ?_⟩
  · by_cases h : d.fst = d'.fst
    · rw [← h]; exact hadj.ne'
    · rw [ite_eq_right h] at hx; rw [← hx]; exact hw2
  · intro h
    rcases dart_edge_eq_mk'_iff'.1 h.symm with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hw1 h2.symm
    · exact hadj.ne h1
  · intro h
    by_cases h' : d.fst = d'.fst
    · rw [ite_eq_left h'] at hx
      rcases dart_edge_eq_mk'_iff'.1 h.symm with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hw2 (hx.trans h2).symm
      · exact hadj.ne (h'.trans h1)
    · rw [ite_eq_right h'] at hx
      rcases dart_edge_eq_mk'_iff'.1 h.symm with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h' h1.symm
      · exact hw2 (hx.trans h1).symm

theorem deleted_connected [Finite V] (hc : ThreeConnected G)
    (hd : ∀ v, (G.neighborSet v).ncard = 3) (d d' : G.Dart) :
    (fromEdgeSet (G.edgeSet \ {d.edge, d'.edge})).Connected := by
  set G' := fromEdgeSet (G.edgeSet \ {d.edge, d'.edge}) with hG'
  have adj' : ∀ {x y}, G.Adj x y → s(x, y) ≠ d.edge → s(x, y) ≠ d'.edge → G'.Adj x y := by
    intro x y h h1 h2
    rw [hG', fromEdgeSet_adj]
    exact ⟨⟨h, by simp [h1, h2]⟩, h.ne⟩
  set S : Set V := {d.fst, d'.fst} with hS
  have hS2 : S.ncard ≤ 2 := by
    have := Set.ncard_insert_le d.fst {d'.fst}
    rw [Set.ncard_singleton] at this
    exact this
  have hcon := hc.2 S hS2 (Set.toFinite _)
  -- outside of `S` everything is connected
  have key : ∀ x y : V, x ∉ S → y ∉ S → G'.Reachable x y := by
    intro x y hx hy
    let f : G.induce Sᶜ →g G' :=
      { toFun := Subtype.val
        map_rel' := by
          rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
          have ha1 : a ≠ d.fst := fun h => ha (by simp [hS, h])
          have ha2 : a ≠ d'.fst := fun h => ha (by simp [hS, h])
          have hb1 : b ≠ d.fst := fun h => hb (by simp [hS, h])
          have hb2 : b ≠ d'.fst := fun h => hb (by simp [hS, h])
          refine adj' hab ?_ ?_
          · intro h
            rcases dart_edge_eq_mk'_iff'.1 h.symm with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact ha1 h1.symm
            · exact hb1 h1.symm
          · intro h
            rcases dart_edge_eq_mk'_iff'.1 h.symm with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact ha2 h1.symm
            · exact hb2 h1.symm }
    exact (hcon.preconnected ⟨x, hx⟩ ⟨y, hy⟩).map f
  have out : ∀ x : V, ∃ w, w ∉ S ∧ G'.Reachable x w := by
    intro x
    by_cases hx : x ∈ S
    · rcases hx with rfl | hx
      · obtain ⟨w, h1, h2, h3, h4, h5⟩ := exists_out hd d d'
        exact ⟨w, by simp [hS, h2, h3], (adj' h1 h4 h5).reachable⟩
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        obtain ⟨w, h1, h2, h3, h4, h5⟩ := exists_out hd d' d
        exact ⟨w, by simp [hS, h2, h3], (adj' h1 h5 h4).reachable⟩
    · exact ⟨x, hx, Reachable.refl _⟩
  have : Nonempty V := ⟨d.fst⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, ha, hxa⟩ := out x
  obtain ⟨b, hb, hyb⟩ := out y
  exact hxa.trans ((key a b ha hb).trans hyb.symm)

theorem card_components_eq_one {W : Type*} {K : SimpleGraph W} (h : K.Connected) :
    Nat.card K.ConnectedComponent = 1 := by
  have := h.preconnected.subsingleton_connectedComponent
  have := h.nonempty
  have : Nonempty K.ConnectedComponent := ⟨K.connectedComponentMk (Classical.arbitrary W)⟩
  exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩

/-- The dual graph is connected, in the form in which `euler_sub` gives it. -/
theorem dual_quot [Finite V] (hG : G.Connected) (hR : R.IsPlane) :
    Nat.card (Quot (R.dualRel ∅)) = 1 := by
  have h := euler_sub hG R hR ∅ (Set.empty_subset _)
  have h1 : Nat.card (fromEdgeSet (∅ : Set (Sym2 V))).ConnectedComponent = Nat.card V := by
    rw [fromEdgeSet_empty]
    refine (Nat.card_eq_of_bijective (⊥ : SimpleGraph V).connectedComponentMk ⟨?_, ?_⟩).symm
    · intro x y hxy
      exact reachable_bot.1 (ConnectedComponent.exact hxy)
    · intro c
      induction c using ConnectedComponent.ind with
      | h v => exact ⟨v, rfl⟩
  rw [h1, Set.ncard_empty] at h
  omega

/-- If all edges that are crossed have the faces `f₀`, `f₁` on their sides, at least `F - 1` components
of the dual graph remain, and all `F` of them if `f₀ = f₁`. -/
theorem quot_lower [Finite V] (A : Set (Sym2 V)) (f₀ f₁ : R.faces)
    (h : ∀ f f', R.dualRel A f f' → (f = f₀ ∧ f' = f₁) ∨ (f = f₁ ∧ f' = f₀)) :
    R.faces.ncard ≤ Nat.card (Quot (R.dualRel A)) + 1 ∧
      (f₀ = f₁ → R.faces.ncard ≤ Nat.card (Quot (R.dualRel A))) := by
  classical
  let k : R.faces → R.faces := fun f => if f = f₁ then f₀ else f
  have hk : ∀ f f', R.dualRel A f f' → k f = k f' := by
    intro f f' hf
    rcases h f f' hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · by_cases h : f = f' <;> simp [k]
    · by_cases h : f = f' <;> simp [k]
  let q : Quot (R.dualRel A) → R.faces := Quot.lift k hk
  have : Finite R.faces := Set.toFinite _
  have : Finite (Quot (R.dualRel A)) := Finite.of_surjective _ Quot.mk_surjective
  have hq : (Set.range q).ncard ≤ Nat.card (Quot (R.dualRel A)) := by
    rw [← Set.image_univ, ← Set.ncard_univ]
    exact Set.ncard_image_le (Set.toFinite _)
  have hF : R.faces.ncard = (Set.univ : Set R.faces).ncard := by
    rw [Set.ncard_univ]; rfl
  constructor
  · have h1 : (Set.univ : Set R.faces) ⊆ insert f₁ (Set.range q) := by
      intro f _
      by_cases hf : f = f₁
      · exact Or.inl hf
      · exact Or.inr ⟨Quot.mk _ f, by simp [q, k, hf]⟩
    have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
    have h3 := Set.ncard_insert_le f₁ (Set.range q)
    omega
  · rintro rfl
    have h1 : (Set.univ : Set R.faces) ⊆ Set.range q := by
      intro f _
      refine ⟨Quot.mk _ f, ?_⟩
      by_cases hf : f = f₀ <;> simp [q, k, hf]
    have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
    omega

section
variable [Finite V] (hc : ThreeConnected G) (hd : ∀ v, (G.neighborSet v).ncard = 3)
  (hG : G.Connected) (hR : R.IsPlane)
include hc hd hG hR

theorem quot_deleted (d d' : G.Dart) :
    (G.edgeSet \ {d.edge, d'.edge}).ncard + 2 =
      Nat.card V + Nat.card (Quot (R.dualRel (G.edgeSet \ {d.edge, d'.edge}))) := by
  have h := euler_sub hG R hR (G.edgeSet \ {d.edge, d'.edge}) Set.sdiff_subset
  rw [card_components_eq_one (deleted_connected hc hd d d')] at h
  omega

/-- No face lies on both sides of an edge. -/
theorem face_ne (d : G.Dart) : R.face d ≠ R.face d.symm := by
  intro h
  have h1 := quot_deleted R hc hd hG hR d d
  have h2 := (quot_lower R (G.edgeSet \ {d.edge, d.edge}) ⟨R.face d, d, rfl⟩ ⟨R.face d, d, rfl⟩ ?_).2 rfl
  · have h3 : (G.edgeSet \ {d.edge, d.edge}).ncard + 1 = G.edgeSet.ncard := by
      rw [Set.pair_eq_singleton]
      exact Set.ncard_sdiff_singleton_add_one d.edge_mem (Set.toFinite _)
    have h4 : Nat.card V + R.faces.ncard = G.edgeSet.ncard + 2 := hR
    omega
  · rintro f f' ⟨e, he, g1, g2⟩
    have he' : e.edge = d.edge := by
      by_contra hne
      exact he ⟨e.edge_mem, by simpa using hne⟩
    left
    rcases (dart_edge_eq_iff _ _).1 he' with rfl | rfl
    · exact ⟨Subtype.ext g1.symm, Subtype.ext (g2.symm.trans h.symm)⟩
    · rw [Dart.symm_symm] at g2
      exact ⟨Subtype.ext (g1.symm.trans h.symm), Subtype.ext g2.symm⟩

/-- Two faces share at most one edge. -/
theorem dart_eq (d d' : G.Dart) (h : R.face d = R.face d') (h' : R.face d.symm = R.face d'.symm) :
    d = d' := by
  by_contra hne
  have hedge : d.edge ≠ d'.edge := by
    intro he
    rcases (dart_edge_eq_iff _ _).1 he with rfl | rfl
    · exact hne rfl
    · exact face_ne R hc hd hG hR _ h.symm
  have h1 := quot_deleted R hc hd hG hR d d'
  have h2 := (quot_lower R (G.edgeSet \ {d.edge, d'.edge}) ⟨R.face d, d, rfl⟩
    ⟨R.face d.symm, d.symm, rfl⟩ ?_).1
  · have h3 : (G.edgeSet \ {d.edge, d'.edge}).ncard + 2 = G.edgeSet.ncard := by
      have h5 := Set.ncard_sdiff_add_ncard_of_subset (s := {d.edge, d'.edge}) (t := G.edgeSet) (by
        rintro e (rfl | rfl)
        · exact d.edge_mem
        · exact d'.edge_mem) (Set.toFinite _)
      rw [Set.ncard_pair hedge] at h5
      exact h5
    have h4 : Nat.card V + R.faces.ncard = G.edgeSet.ncard + 2 := hR
    omega
  · rintro f f' ⟨e, he, g1, g2⟩
    have he' : e.edge = d.edge ∨ e.edge = d'.edge := by
      by_contra hne
      exact he ⟨e.edge_mem, by simpa using hne⟩
    rcases he' with he' | he' <;> rcases (dart_edge_eq_iff _ _).1 he' with rfl | rfl
    · exact Or.inl ⟨Subtype.ext g1.symm, Subtype.ext g2.symm⟩
    · rw [Dart.symm_symm] at g2
      exact Or.inr ⟨Subtype.ext g1.symm, Subtype.ext g2.symm⟩
    · exact Or.inl ⟨Subtype.ext (g1.symm.trans h.symm), Subtype.ext (g2.symm.trans h'.symm)⟩
    · rw [Dart.symm_symm] at g2
      exact Or.inr ⟨Subtype.ext (g1.symm.trans h'.symm), Subtype.ext (g2.symm.trans h.symm)⟩

end

/-- A face of a triangle-free graph does not have one or three darts. -/
theorem face_ncard_ne [Finite V] (ht : G.CliqueFree 3) (d : G.Dart) :
    (R.face d).ncard ≠ 1 ∧ (R.face d).ncard ≠ 3 := by
  have hne : ∀ e : G.Dart, R.along e ≠ e := by
    intro e h
    have := fst_along R e
    rw [h] at this
    exact e.fst_ne_snd this
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 h
    have h1 : d ∈ R.face d := self_mem_face R d
    have h2 : R.along d ∈ R.face d := ⟨1, rfl⟩
    rw [ha] at h1 h2
    exact hne d (h2.trans h1.symm)
  · intro h
    -- the third power of `along` fixes `d`
    have h3 : R.along (R.along (R.along d)) = d := by
      by_contra h3
      have hinj : Function.Injective R.along := (phi R).injective
      have h2 : R.along (R.along d) ≠ d := by
        intro h2
        have hsub : R.face d ⊆ {d, R.along d} := by
          rintro e ⟨k, rfl⟩
          induction k with
          | zero => exact Or.inl rfl
          | succ k ih =>
            rw [Function.iterate_succ_apply']
            rcases ih with ih | ih
            · rw [ih]; exact Or.inr rfl
            · rw [show R.along^[k] d = R.along d from ih, h2]; exact Or.inl rfl
        have := Set.ncard_le_ncard hsub (Set.toFinite _)
        have := Set.ncard_insert_le d {R.along d}
        rw [Set.ncard_singleton] at this
        omega
      have hsub : ({d, R.along d, R.along (R.along d), R.along (R.along (R.along d))} : Set G.Dart)
          ⊆ R.face d := by
        rintro e (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      have h4 := Set.ncard_le_ncard hsub (Set.toFinite _)
      have hx : (R.along d) ≠ R.along (R.along (R.along d)) := fun h => h2 (hinj h).symm
      rw [Set.ncard_insert_of_notMem (by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨(hne d).symm, h2.symm, Ne.symm h3⟩) (Set.toFinite _),
        Set.ncard_insert_of_notMem (by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨(hne _).symm, hx⟩) (Set.toFinite _),
        Set.ncard_pair (hne _).symm, h] at h4
      omega
    classical
    have a1 := d.adj
    have a2 := (R.along d).adj
    have a3 := (R.along (R.along d)).adj
    have e1 := fst_along R d
    have e2 := fst_along R (R.along d)
    have e3 := fst_along R (R.along (R.along d))
    rw [h3] at e3
    rw [e1] at a2
    rw [e2, ← e3] at a3
    exact ht {d.fst, d.snd, (R.along d).snd} (is3Clique_triple_iff.2 ⟨a1, a3.symm, a2⟩)

end PlaneGraph.CubicProof
