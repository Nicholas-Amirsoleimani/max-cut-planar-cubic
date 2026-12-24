module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators

/-! # The examples: the piece, a dodecahedron without one vertex

The piece has the vertices `0, …, 18` and the half-edges `(x, i)`, in the cyclic order around `x`.  The
half-edges `(0, 0)`, `(1, 0)`, `(2, 0)` lead outside; `T` sends each of the others to the other half of
its edge.  There are nine faces inside, with the numbers `0, …, 8`; the numbers `9`, `10`, `11` belong
to the parts of the boundary that end at the vertices `0`, `1`, `2`. -/

@[expose] public section

namespace PlaneGraph.SharpProof

/-- the half-edge `(x, i)` is the number `3 x + i` -/
def tab : List ℕ :=
  [0, 10, 25, 0, 17, 14, 0, 22, 20, 28, 1, 13, 32, 11, 5, 19, 35, 4, 37, 15, 8, 41, 7, 24, 23, 2,
    43, 44, 9, 45, 34, 46, 12, 49, 30, 16, 50, 18, 40, 51, 38, 21, 52, 26, 27, 29, 31, 55, 56, 33,
    36, 39, 42, 54, 53, 47, 48]

/-- the other half of an edge inside the piece -/
def T (z : Fin 19 × Fin 3) : Fin 19 × Fin 3 :=
  let t := tab.getD (3 * z.1.1 + z.2.1) 0
  (Fin.ofNat 19 (t / 3), Fin.ofNat 3 (t % 3))

/-- the half-edge lies inside the piece -/
def In (z : Fin 19 × Fin 3) : Prop := ¬ (z.1.1 < 3 ∧ z.2 = 0)

instance (z : Fin 19 × Fin 3) : Decidable (In z) := inferInstanceAs (Decidable (¬ _))

/-- the three vertices with an edge that leads outside -/
def pv (j : Fin 3) : Fin 19 := Fin.castLE (by omega) j

/-- table of the faces -/
def ftab : List (Fin 12) :=
  [9, 10, 0, 10, 11, 1, 11, 9, 2, 3, 0, 10, 1, 3, 10, 11, 4, 1, 2, 4, 11, 5, 2, 9, 5, 9, 0, 6, 0,
    3, 1, 7, 3, 4, 7, 1, 8, 4, 2, 5, 8, 2, 6, 5, 0, 6, 3, 7, 8, 7, 4, 8, 5, 6, 8, 6, 7]

/-- the face of a half-edge -/
def fc (z : Fin 19 × Fin 3) : Fin 12 := ftab.getD (3 * z.1.1 + z.2.1) 0

/-- table: a half-edge on every face -/
def rtab : List ℕ := [2, 5, 8, 9, 16, 21, 27, 31, 36, 0, 3, 6]

/-- a half-edge on every face -/
def frep (f : Fin 12) : Fin 19 × Fin 3 :=
  let t := rtab.getD f.1 0
  (Fin.ofNat 19 (t / 3), Fin.ofNat 3 (t % 3))

/-- the half-edge that follows on the boundary of a face -/
def step (z : Fin 19 × Fin 3) : Fin 19 × Fin 3 := ((T z).1, (T z).2 + 1)

theorem T_in : ∀ z, In z → In (T z) := by decide +kernel
theorem T_T : ∀ z, In z → T (T z) = z := by decide +kernel
theorem T_ne : ∀ z, In z → (T z).1 ≠ z.1 := by decide +kernel
theorem T_inj : ∀ x i j, In (x, i) → In (x, j) → (T (x, i)).1 = (T (x, j)).1 → i = j := by
  decide +kernel
theorem T_tri : ∀ x i j l, In (x, i) → In (x, j) → In ((T (x, i)).1, l) →
    (T ((T (x, i)).1, l)).1 ≠ (T (x, j)).1 := by decide +kernel

theorem fc_step : ∀ z, In z → fc (step z) = fc z := by decide +kernel
theorem fc_out : ∀ j : Fin 3, (fc (pv j, 0)).1 = 9 + j.1 := by decide +kernel
theorem fc_enter : ∀ j : Fin 3, (fc (pv j, 1)).1 = 9 + (j + 1).1 := by decide +kernel
theorem fc_frep : ∀ f, fc (frep f) = f := by decide +kernel
theorem frep_out : ∀ f : Fin 12, ∀ h : 9 ≤ f.1, frep f = (pv ⟨f.1 - 9, by omega⟩, 0) := by
  decide +kernel
theorem reach_frep : ∀ z, ∃ n, n < 5 ∧ step^[n] z = frep (fc z) ∧ ∀ m, m < n → In (step^[m] z) := by
  decide +kernel
theorem reach_out : ∀ j : Fin 3, step^[3] (pv j, 1) = (pv (j + 1), 0) ∧
    ∀ m, m < 3 → In (step^[m] (pv j, 1)) := by decide +kernel

/-! ### Three paths from every vertex to the vertices `0`, `1`, `2` -/

/-- table of the paths -/
def ptab : List (List (List (Fin 19))) :=
  [[[], [3, 4, 1], [8, 7, 2]], [[4, 3, 0], [], [5, 6, 2]], [[7, 8, 0], [6, 5, 1], []], [[0], [4,
    1], [9, 14, 8, 7, 2]], [[3, 0], [1], [10, 11, 5, 6, 2]], [[11, 10, 4, 3, 0], [1], [6, 2]],
    [[12, 13, 7, 8, 0], [5, 1], [2]], [[8, 0], [13, 12, 6, 5, 1], [2]], [[0], [14, 9, 3, 4, 1], [7,
    2]], [[3, 0], [15, 10, 4, 1], [14, 8, 7, 2]], [[15, 9, 3, 0], [4, 1], [11, 5, 6, 2]], [[10, 4,
    3, 0], [5, 1], [16, 12, 6, 2]], [[13, 7, 8, 0], [16, 11, 5, 1], [6, 2]], [[17, 14, 8, 0], [12,
    6, 5, 1], [7, 2]], [[8, 0], [9, 3, 4, 1], [17, 13, 7, 2]], [[9, 3, 0], [10, 4, 1], [18, 17, 13,
    7, 2]], [[18, 17, 14, 8, 0], [11, 5, 1], [12, 6, 2]], [[14, 8, 0], [18, 15, 10, 4, 1], [13, 7,
    2]], [[17, 14, 8, 0], [15, 10, 4, 1], [16, 12, 6, 2]]]

/-- a path from `y` to `pv j`, without its first vertex -/
def path (y : Fin 19) (j : Fin 3) : List (Fin 19) := (ptab.getD y.1 []).getD j.1 []

/-- neighbors in the piece -/
def Pa (x y : Fin 19) : Prop := ∃ i, In (x, i) ∧ (T (x, i)).1 = y

instance (x y : Fin 19) : Decidable (Pa x y) := inferInstanceAs (Decidable (∃ _, _))

/-- `l` is a walk from `x` to `z`, without its first vertex -/
def Walk : Fin 19 → List (Fin 19) → Fin 19 → Prop
  | x, [], z => x = z
  | x, y :: l, z => Pa x y ∧ Walk y l z

instance Walk.dec : ∀ x l z, Decidable (Walk x l z)
  | x, [], z => inferInstanceAs (Decidable (x = z))
  | x, y :: l, z => @instDecidableAnd _ _ _ (Walk.dec y l z)

theorem path_walk : ∀ y j, Walk y (path y j) (pv j) := by decide +kernel
theorem path_two : ∀ y a b, y ≠ a → y ≠ b → ∃ j, a ∉ path y j ∧ b ∉ path y j := by decide +kernel
theorem path_one : ∀ y z a, y ≠ a → z ≠ a → ∃ j, a ∉ path y j ∧ a ∉ path z j := by decide +kernel

theorem walk_const {α : Type*} {g : Fin 19 → α} {D : Fin 19 → Prop}
    (h : ∀ x y, Pa x y → ¬ D x → ¬ D y → g x = g y) :
    ∀ l x z, Walk x l z → ¬ D x → (∀ y ∈ l, ¬ D y) → g x = g z ∧ ¬ D z := by
  intro l
  induction l with
  | nil =>
    intro x z hw hx _
    obtain rfl : x = z := hw
    exact ⟨rfl, hx⟩
  | cons y l ih =>
    intro x z hw hx hl
    have hy := hl y (by simp)
    have := ih y z hw.2 hy fun w hw => hl w (by simp [hw])
    exact ⟨(h x y hw.1 hx hy).trans this.1, this.2⟩

end PlaneGraph.SharpProof
