module

public import MaxCut.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! # Euler's formula, first part: quotients, faces, and the lemma about a crossed cycle -/

@[expose] public section

namespace PlaneGraph.EulerProof

/-! ## Counting the classes of a relation -/

section quot
variable {α : Type*} [Finite α]

/-- A relation that identifies no more has at least as many classes. -/
theorem card_quot_le (r r' : α → α → Prop) (h : ∀ x y, r' x y → Quot.mk r x = Quot.mk r y) :
    Nat.card (Quot r) ≤ Nat.card (Quot r') := by
  refine Nat.card_le_card_of_surjective (Quot.lift (Quot.mk r) h) ?_
  rintro ⟨x⟩
  exact ⟨Quot.mk _ x, rfl⟩

/-- If one more pair is identified, at most one class is lost. -/
theorem card_quot_le_succ (r r' : α → α → Prop) (a b : α)
    (h : ∀ x y, r' x y → Quot.mk r x = Quot.mk r y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) :
    Nat.card (Quot r) ≤ Nat.card (Quot r') + 1 := by
  classical
  let g : Quot r' → Quot r := Quot.lift
    (fun x => if Quot.mk r x = Quot.mk r b then Quot.mk r a else Quot.mk r x) (by
      intro x y hxy
      rcases h x y hxy with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [h]
      · simp
      · simp)
  have hs : Function.Surjective (fun o : Option (Quot r') => o.elim (Quot.mk r b) g) := by
    rintro ⟨x⟩
    by_cases hx : Quot.mk r x = Quot.mk r b
    · exact ⟨none, hx.symm⟩
    · refine ⟨some (Quot.mk _ x), ?_⟩
      show (if Quot.mk r x = Quot.mk r b then Quot.mk r a else Quot.mk r x) = _
      rw [ite_eq_right hx]
  have := Nat.card_le_card_of_surjective _ hs
  rwa [Finite.card_option] at this

end quot

variable {V : Type*} [Finite V]

theorem card_component (G : SimpleGraph V) :
    Nat.card G.ConnectedComponent = Nat.card (Quot G.Adj) := by
  apply le_antisymm
  · exact card_quot_le G.Reachable G.Adj fun x y h => Quot.sound h.reachable
  · refine card_quot_le G.Adj G.Reachable fun x y h => ?_
    obtain ⟨p⟩ := h
    induction p with
    | nil => rfl
    | cons h _ ih => exact (Quot.sound h).trans ih

/-! ## Faces -/

section face
variable {G : SimpleGraph V} (R : Rotation G)

/-- The walk along the faces as a permutation of the darts. -/
def alongPerm : Equiv.Perm G.Dart := (SimpleGraph.Dart.symm_involutive.toPerm _).trans R.next

theorem alongPerm_apply (d : G.Dart) : alongPerm R d = R.along d := rfl

theorem along_injective : Function.Injective R.along := (alongPerm R).injective

theorem mem_face {d e : G.Dart} : e ∈ R.face d ↔ (alongPerm R).SameCycle d e := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [zpow_natCast, ← hk, Equiv.Perm.coe_pow]
    rfl
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    refine ⟨k, ?_⟩
    rw [← hk, Equiv.Perm.coe_pow]
    rfl

theorem mem_face_self (d : G.Dart) : d ∈ R.face d := ⟨0, rfl⟩

theorem face_eq_iff {d e : G.Dart} : R.face d = R.face e ↔ (alongPerm R).SameCycle d e := by
  constructor
  · intro h
    rw [← mem_face, h]
    exact mem_face_self R e
  · intro h
    ext x
    rw [mem_face, mem_face]
    exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩

theorem face_along (d : G.Dart) : R.face (R.along d) = R.face d :=
  ((face_eq_iff R).2 ⟨1, by simp [alongPerm_apply]⟩).symm

theorem along_symm (d : G.Dart) : R.along d.symm = R.next d := by
  rw [Rotation.along, SimpleGraph.Dart.symm_symm]

theorem face_next (d : G.Dart) : R.face (R.next d) = R.face d.symm := by
  rw [← along_symm, face_along]

/-- The face to which a dart belongs, as an element of the set of faces. -/
def toFace (d : G.Dart) : R.faces := ⟨R.face d, d, rfl⟩

/-- **The lemma about a crossed cycle.**  `S` is a set of darts that is closed under walking along the
faces (a union of faces), and it contains with a dart also the reversed dart, unless the edge
belongs to `A` or is `d`.  The boundary of `S` is balanced at every vertex.  So the edge `d` cannot be
the only edge that leaves a set `U` which is closed under the edges of `A`. -/
theorem crossing (A : Set (Sym2 V)) (d : G.Dart) (S : G.Dart → Prop) (U : V → Prop)
    (hS : ∀ x, S (R.along x) ↔ S x)
    (hA : ∀ x : G.Dart, x.edge ∉ A → x.edge ≠ d.edge → (S x ↔ S x.symm))
    (hd : S d) (hd' : ¬ S d.symm)
    (hU : ∀ x : G.Dart, x.edge ∈ A → (U x.fst ↔ U x.snd)) (hfst : U d.fst) : U d.snd := by
  classical
  by_contra hsnd
  have := Fintype.ofFinite G.Dart
  let f : G.Dart → ℤ := fun x => if S x then 1 else 0
  let u : V → ℤ := fun v => if U v then 1 else 0
  have h1 : ∑ x : G.Dart, u x.fst * f x.symm = ∑ x : G.Dart, u x.fst * f x := by
    rw [← Equiv.sum_comp R.next (fun x : G.Dart => u x.fst * f x)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : f (R.next x) = f x.symm := by
      have := hS x.symm
      rw [along_symm] at this
      simp only [f, this]
    rw [this, R.fst_next]
  have h2 : ∑ x : G.Dart, u x.fst * u x.snd * f x.symm = ∑ x : G.Dart, u x.fst * u x.snd * f x := by
    rw [← Equiv.sum_comp (SimpleGraph.Dart.symm_involutive.toPerm _)
      (fun x : G.Dart => u x.fst * u x.snd * f x)]
    refine Finset.sum_congr rfl fun x _ => ?_
    show u x.fst * u x.snd * f x.symm = u x.snd * u x.fst * f x.symm
    ring
  have h3 : ∑ x : G.Dart, u x.fst * (1 - u x.snd) * (f x - f x.symm) = 0 := by
    have : ∀ x : G.Dart, u x.fst * (1 - u x.snd) * (f x - f x.symm) =
        (u x.fst * f x - u x.fst * f x.symm) -
          (u x.fst * u x.snd * f x - u x.fst * u x.snd * f x.symm) := fun x => by ring
    simp only [this, Finset.sum_sub_distrib, h1, h2, sub_self]
  rw [Finset.sum_eq_single d] at h3
  · simp [u, f, hfst, hsnd, hd, hd'] at h3
  · intro x _ hx
    by_cases hxA : x.edge ∈ A
    · have := hU x hxA
      by_cases h : U x.fst
      · simp [u, this.1 h]
      · simp [u, h]
    · by_cases hxd : x.edge = d.edge
      · rcases (SimpleGraph.dart_edge_eq_iff x d).1 hxd with h | h
        · exact absurd h hx
        · subst h
          have : u d.symm.fst = 0 := by simp [u, hsnd]
          rw [this]
          ring
      · have := hA x hxA hxd
        simp only [f, this]
        ring
  · simp

end face

end PlaneGraph.EulerProof
