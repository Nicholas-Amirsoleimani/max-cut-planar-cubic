module

public import MaxCut.SharpConn
public import MaxCut.SharpFaces

/-! # The examples: the final theorem

The graph `G k` is carried over to the vertices `Fin (38 k)`. -/

@[expose] public section

namespace PlaneGraph.SharpProof

section Transport
variable {V W : Type*} {G' : SimpleGraph W} {G : SimpleGraph V} (e : G' ≃g G)

/-- the darts of isomorphic graphs -/
def dartEquiv : G'.Dart ≃ G.Dart where
  toFun d := ⟨(e d.fst, e d.snd), e.map_adj_iff.2 d.adj⟩
  invFun d := ⟨(e.symm d.fst, e.symm d.snd), e.symm.map_adj_iff.2 d.adj⟩
  left_inv d := by
    apply SimpleGraph.Dart.ext
    exact Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _)
  right_inv d := by
    apply SimpleGraph.Dart.ext
    exact Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _)

theorem dartEquiv_fst (d : G'.Dart) : (dartEquiv e d).fst = e d.fst := rfl
theorem dartEquiv_symm (d : G'.Dart) : (dartEquiv e d).symm = dartEquiv e d.symm := rfl

/-- a rotation system on an isomorphic graph -/
def pull (R : Rotation G) : Rotation G' where
  next := (dartEquiv e).trans (R.next.trans (dartEquiv e).symm)
  fst_next d := by
    apply e.injective
    rw [← dartEquiv_fst]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [R.fst_next, dartEquiv_fst]
  sameCycle d d' h := by
    obtain ⟨n, hn⟩ := R.sameCycle (dartEquiv e d) (dartEquiv e d') (congrArg e h)
    refine ⟨n, ?_⟩
    have h1 : (dartEquiv e).trans (R.next.trans (dartEquiv e).symm) =
        (dartEquiv e).symm.permCongr R.next :=
      Equiv.ext fun _ => rfl
    rw [h1, ← Equiv.permCongrHom_coe, ← map_zpow, Equiv.permCongrHom_coe, Equiv.permCongr_apply,
      Equiv.symm_symm, hn, Equiv.symm_apply_apply]

theorem pull_along (R : Rotation G) (d : G'.Dart) :
    dartEquiv e ((pull e R).along d) = R.along (dartEquiv e d) :=
  (dartEquiv e).apply_symm_apply _

theorem pull_iterate (R : Rotation G) (n : ℕ) (d : G'.Dart) :
    dartEquiv e ((pull e R).along^[n] d) = R.along^[n] (dartEquiv e d) := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, pull_along]

theorem pull_face (R : Rotation G) (d : G'.Dart) :
    dartEquiv e '' (pull e R).face d = R.face (dartEquiv e d) := by
  ext x
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, (pull_iterate e R n d).symm⟩
  · rintro ⟨n, rfl⟩
    exact ⟨_, ⟨n, rfl⟩, pull_iterate e R n d⟩

theorem pull_faces (R : Rotation G) : (pull e R).faces.ncard = R.faces.ncard := by
  have h : R.faces = Set.image (dartEquiv e) '' (pull e R).faces := by
    ext s
    constructor
    · rintro ⟨d, rfl⟩
      obtain ⟨d, rfl⟩ := (dartEquiv e).surjective d
      exact ⟨_, ⟨d, rfl⟩, pull_face e R d⟩
    · rintro ⟨_, ⟨d, rfl⟩, rfl⟩
      exact ⟨_, (pull_face e R d).symm⟩
  rw [h, Set.ncard_image_of_injective _ (dartEquiv e).injective.image_injective]

include e in
theorem edges_iso : G'.edgeSet.ncard = G.edgeSet.ncard := Nat.card_congr e.mapEdgeSet

theorem pull_isPlane {R : Rotation G} (h : R.IsPlane) : (pull e R).IsPlane := by
  rw [Rotation.IsPlane, pull_faces, edges_iso e, Nat.card_congr e.toEquiv]
  exact h

end Transport

/-- **The constant 47/38 is best possible** (Theorem 1.1 of the paper, second part). -/
theorem bipartite_subgraph_sharp (k : ℕ) (hk : 1 ≤ k) :
    ∃ G : SimpleGraph (Fin (38 * k)), ThreeConnected G ∧ (∀ v, (G.neighborSet v).ncard = 3) ∧
      IsConnectedPlanar G ∧ G.CliqueFree 3 ∧ ∀ B ≤ G, B.Colorable 2 → B.edgeSet.ncard ≤ 47 * k := by
  have hcard : Fintype.card (Fin (38 * k)) = Fintype.card (Vx k) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; omega
  let q : Fin (38 * k) ≃ Vx k := Fintype.equivOfCardEq hcard
  let e : (M k).graph.comap q ≃g (M k).graph := SimpleGraph.Iso.comap q (M k).graph
  have h3 : ThreeConnected ((M k).graph.comap q) := by
    apply threeConnected_of
    · simp only [Nat.card_eq_fintype_card, Fintype.card_fin]; omega
    · intro a b f hf x y h1 h2 h3 h4
      have := conn hk (q a) (q b) (fun v => f (q.symm v)) (by
        intro u v huv h1 h2 h3 h4
        apply hf
        · change (M k).graph.Adj (q (q.symm u)) (q (q.symm v))
          rwa [q.apply_symm_apply, q.apply_symm_apply]
        · exact fun e => h1 (q.symm_apply_eq.1 e)
        · exact fun e => h2 (q.symm_apply_eq.1 e)
        · exact fun e => h3 (q.symm_apply_eq.1 e)
        · exact fun e => h4 (q.symm_apply_eq.1 e)) (q x) (q y)
        (q.injective.ne h1) (q.injective.ne h2) (q.injective.ne h3) (q.injective.ne h4)
      simpa only [q.symm_apply_apply] using this
  refine ⟨(M k).graph.comap q, h3, ?_, ⟨connected_of_three h3, pull e (M k).rot,
    pull_isPlane e (isPlane hk)⟩, cliqueFree.comap ⟨e.toEmbedding.toCopy⟩, ?_⟩
  · intro v
    have : ((M k).graph.comap q).neighborSet v = q.symm '' (M k).graph.neighborSet (q v) := by
      rw [Equiv.image_symm_eq_preimage]; rfl
    rw [this, Set.ncard_image_of_injective _ q.symm.injective, CMap.ncard_neighborSet]
  · intro B hB hc
    let e' : B.comap q.symm ≃g B := SimpleGraph.Iso.comap q.symm B
    rw [← edges_iso e']
    apply cut
    · intro x y hxy
      have : (M k).graph.Adj (q (q.symm x)) (q (q.symm y)) := hB hxy
      rwa [q.apply_symm_apply, q.apply_symm_apply] at this
    · exact hc.of_hom e'.toEmbedding.toHom

end PlaneGraph.SharpProof
