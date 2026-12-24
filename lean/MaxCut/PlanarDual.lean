module

public import MaxCut.PlanarBasic

/-! # Planar part, 2: the components of the dual graph when the edges inside `X` are not crossed -/

@[expose] public section

namespace PlaneGraph.PlanarProof
open SimpleGraph
variable {V : Type*} {H : SimpleGraph V} {R : Rotation H}

/-- The edges with both ends in `X`. -/
def inner (H : SimpleGraph V) (X : Set V) : Set (Sym2 V) := {e ∈ H.edgeSet | ∀ v ∈ e, v ∈ X}

theorem edge_mem_inner {X : Set V} (d : H.Dart) : d.edge ∈ inner H X ↔ d.fst ∈ X ∧ d.snd ∈ X := by
  simp only [inner, Set.mem_ofPred_eq, Dart.edge_mem, true_and]
  simp [Dart.edge, -Dart.sym2Mk_fst_snd]

/-- The faces with all vertices in `X`. -/
def facesIn (R : Rotation H) (X : Set V) : Set (Set H.Dart) := {f ∈ R.faces | ∀ d ∈ f, d.fst ∈ X}

/-- The face `f` has a vertex in `K`. -/
def Touches (f : Set H.Dart) (K : Set V) : Prop := ∃ d ∈ f, d.fst ∈ K

theorem Tri.touches_unique (t : Tri H R) {X K K' : Set V} (hK : IsSide H X K) (hK' : IsSide H X K')
    {f : Set H.Dart} (hf : f ∈ R.faces) (h : Touches f K) (h' : Touches f K') : K = K' := by
  obtain ⟨d0, rfl⟩ := hf
  obtain ⟨d, hd, hdK⟩ := h
  obtain ⟨e, he, heK⟩ := h'
  rw [← t.face_of_mem hd, t.face_eq] at he
  refine side_eq hK hK' (v := e.fst) ?_ heK
  have hX := side_notMem hK' heK
  rcases he with rfl | rfl | rfl
  · exact hdK
  · exact side_adj hK hdK hX (by rw [along_fst]; exact d.adj)
  · exact side_adj hK hdK hX (by rw [along_fst]; exact (t.adj_third' d).symm)

theorem Tri.touches_rel (t : Tri H R) {X K : Set V} (hK : IsSide H X K) {f f' : R.faces}
    (hr : R.dualRel (inner H X) f f') (h : Touches f.1 K) : Touches f'.1 K := by
  obtain ⟨d, hd, h1, h2⟩ := hr
  rw [edge_mem_inner, not_and_or] at hd
  rcases hd with hd | hd
  · obtain ⟨K', hK', hv⟩ := side_exists (H := H) hd
    have e := t.touches_unique hK hK' f.2 h ⟨d, h1 ▸ mem_face_self R d, hv⟩
    subst e
    exact ⟨R.along d.symm, h2 ▸ mem_face_along R _, by rw [along_fst]; exact hv⟩
  · obtain ⟨K', hK', hv⟩ := side_exists (H := H) hd
    have e := t.touches_unique hK hK' f.2 h
      ⟨R.along d, h1 ▸ mem_face_along R d, by rw [along_fst]; exact hv⟩
    subst e
    exact ⟨d.symm, h2 ▸ mem_face_self R _, hv⟩

theorem dualRel_symm {A : Set (Sym2 V)} {f f' : R.faces} (h : R.dualRel A f f') :
    R.dualRel A f' f := by
  obtain ⟨d, hd, h1, h2⟩ := h
  exact ⟨d.symm, by simpa using hd, h2, by simpa using h1⟩

theorem rel_touches {X : Set V} {f f' : R.faces} (hr : R.dualRel (inner H X) f f') :
    ∃ K, IsSide H X K ∧ Touches f.1 K := by
  obtain ⟨d, hd, h1, h2⟩ := hr
  rw [edge_mem_inner, not_and_or] at hd
  rcases hd with hd | hd
  · obtain ⟨K', hK', hv⟩ := side_exists (H := H) hd
    exact ⟨K', hK', d, h1 ▸ mem_face_self R d, hv⟩
  · obtain ⟨K', hK', hv⟩ := side_exists (H := H) hd
    exact ⟨K', hK', R.along d, h1 ▸ mem_face_along R d, by rw [along_fst]; exact hv⟩

theorem mem_facesIn {X : Set V} {f : R.faces} (h : ¬ ∃ K, IsSide H X K ∧ Touches f.1 K) :
    f.1 ∈ facesIn R X := by
  refine ⟨f.2, fun d hd => ?_⟩
  by_contra hX
  obtain ⟨K, hK, hv⟩ := side_exists (H := H) hX
  exact h ⟨K, hK, d, hd, hv⟩

theorem not_touches {X K : Set V} (hK : IsSide H X K) {f : Set H.Dart} (h : f ∈ facesIn R X) :
    ¬ Touches f K := fun ⟨d, hd, hv⟩ => side_notMem hK hv (h.2 d hd)

/-- The dual component of the face of a directed edge. -/
def cls (R : Rotation H) (A : Set (Sym2 V)) (d : H.Dart) : Quot (R.dualRel A) :=
  Quot.mk _ ⟨R.face d, d, rfl⟩

theorem Tri.cls_of_mem (t : Tri H R) {A : Set (Sym2 V)} {d e : H.Dart} (h : e ∈ R.face d) :
    cls R A e = cls R A d := by
  unfold cls; congr 2; exact t.face_of_mem h

theorem cls_symm {A : Set (Sym2 V)} {d : H.Dart} (h : d.edge ∉ A) : cls R A d.symm = cls R A d :=
  (Quot.sound ⟨d, h, rfl, rfl⟩).symm

theorem Tri.cls_vertex [Finite V] (t : Tri H R) {X : Set V} {d e : H.Dart} (hd : d.fst ∉ X)
    (h : e.fst = d.fst) : cls R (inner H X) e = cls R (inner H X) d := by
  obtain ⟨i, -, hi⟩ := (R.sameCycle d e h.symm).exists_pow_eq'
  have key : ∀ i : ℕ, ((R.next ^ i) d).fst = d.fst ∧
      cls R (inner H X) ((R.next ^ i) d) = cls R (inner H X) d := by
    intro i
    induction i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      refine ⟨(R.fst_next _).trans ih.1, ?_⟩
      rw [next_eq, t.cls_of_mem (mem_face_along R _), cls_symm, ih.2]
      rw [edge_mem_inner, ih.1]
      exact fun h => hd h.1
  rw [← hi]
  exact (key i).2

theorem Tri.cls_side [Finite V] (t : Tri H R) {X K : Set V} (hK : IsSide H X K) {d e : H.Dart}
    (hd : d.fst ∈ K) (he : e.fst ∈ K) : cls R (inner H X) e = cls R (inner H X) d := by
  refine side_closed hK (P := fun v => ∀ e : H.Dart, e.fst = v →
    cls R (inner H X) e = cls R (inner H X) d) ?_ hd he
    (fun e he => t.cls_vertex (side_notMem hK hd) he) e rfl
  intro a b ha hb hab h e he
  rw [← h ⟨(a, b), hab⟩ rfl, ← cls_symm (d := ⟨(a, b), hab⟩)]
  · exact t.cls_vertex hb he
  · rw [edge_mem_inner]; exact fun h => ha h.1

open Classical in
/-- The component of a face: the face itself if its vertices are in `X`, otherwise the side that it
touches. -/
noncomputable def label (R : Rotation H) (X : Set V) (f : R.faces) :
    facesIn R X ⊕ {K | IsSide H X K} :=
  if h : ∃ K, IsSide H X K ∧ Touches f.1 K then Sum.inr ⟨h.choose, h.choose_spec.1⟩
  else Sum.inl ⟨f.1, mem_facesIn h⟩

theorem Tri.label_inr (t : Tri H R) {X K : Set V} (hK : IsSide H X K) {f : R.faces}
    (h : Touches f.1 K) : label R X f = Sum.inr ⟨K, hK⟩ := by
  have hex : ∃ K, IsSide H X K ∧ Touches f.1 K := ⟨K, hK, h⟩
  rw [label, dite_eq_left hex]
  congr 2
  exact t.touches_unique hex.choose_spec.1 hK f.2 hex.choose_spec.2 h

theorem label_inl {X : Set V} {f : R.faces} (h : ¬ ∃ K, IsSide H X K ∧ Touches f.1 K) :
    label R X f = Sum.inl ⟨f.1, mem_facesIn h⟩ := by
  rw [label, dite_eq_right h]

theorem Tri.label_rel (t : Tri H R) {X : Set V} {f f' : R.faces}
    (hr : R.dualRel (inner H X) f f') : label R X f = label R X f' := by
  obtain ⟨K, hK, h⟩ := rel_touches hr
  rw [t.label_inr hK h, t.label_inr hK (t.touches_rel hK hr h)]

theorem Tri.exists_dart (t : Tri H R) (v : V) : ∃ d : H.Dart, d.fst = v := by
  have : Nontrivial V := by
    have := t.four
    have : Finite V := Nat.finite_of_card_ne_zero (by omega)
    exact Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨w, hw⟩ := t.connected.preconnected.exists_adj_of_nontrivial v
  exact ⟨⟨(v, w), hw⟩, rfl⟩

/-- The dual graph without the edges inside `X`: its components are the faces with all vertices in
`X` and, one for each, the sides of `X`. -/
theorem Tri.dual_card [Finite V] (t : Tri H R) (X : Set V) :
    Nat.card (Quot (R.dualRel (inner H X))) = (facesIn R X).ncard + {K | IsSide H X K}.ncard := by
  have hb : Function.Bijective (Quot.lift (label R X) fun _ _ h => t.label_rel h) := by
    constructor
    · refine Quot.ind fun f => Quot.ind fun f' => ?_
      intro h
      change label R X f = label R X f' at h
      by_cases hf : ∃ K, IsSide H X K ∧ Touches f.1 K
      · by_cases hf' : ∃ K, IsSide H X K ∧ Touches f'.1 K
        · obtain ⟨K, hK, hfK⟩ := hf
          obtain ⟨K', hK', hfK'⟩ := hf'
          rw [t.label_inr hK hfK, t.label_inr hK' hfK'] at h
          obtain rfl : K = K' := by simpa using h
          obtain ⟨d, hd, hdK⟩ := hfK
          obtain ⟨d', hd', hdK'⟩ := hfK'
          have e1 : ∀ (f : R.faces) (d : H.Dart), d ∈ f.1 →
              Quot.mk (R.dualRel (inner H X)) f = cls R (inner H X) d := by
            rintro ⟨_, e, rfl⟩ d hd
            exact (t.cls_of_mem hd).symm
          rw [e1 f d hd, e1 f' d' hd']
          exact t.cls_side hK hdK' hdK
        · obtain ⟨K, hK, hfK⟩ := hf
          rw [t.label_inr hK hfK, label_inl hf'] at h
          simp at h
      · by_cases hf' : ∃ K, IsSide H X K ∧ Touches f'.1 K
        · obtain ⟨K, hK, hfK⟩ := hf'
          rw [t.label_inr hK hfK, label_inl hf] at h
          simp at h
        · rw [label_inl hf, label_inl hf'] at h
          have : f = f' := Subtype.ext (by simpa using h)
          rw [this]
    · rintro (⟨f, hf⟩ | ⟨K, hK⟩)
      · refine ⟨Quot.mk _ ⟨f, hf.1⟩, ?_⟩
        exact label_inl fun ⟨K, hK, h⟩ => not_touches hK hf h
      · obtain ⟨v, hv⟩ := side_nonempty hK
        obtain ⟨d, rfl⟩ := t.exists_dart v
        exact ⟨Quot.mk _ ⟨R.face d, d, rfl⟩, t.label_inr hK ⟨d, mem_face_self R d, hv⟩⟩
  have : Finite (R.faces) := Set.toFinite _
  rw [Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_sum]
  rfl

end PlaneGraph.PlanarProof
