module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Ring.Rat

/-!
# Largest cuts of planar cubic graphs and T-joins in triangulations: definitions

Plane graphs are described by rotation systems: a rotation system tells for every vertex in which
cyclic order the edges leave it.  It determines the faces.  A connected graph is planar if and only
if it has a rotation system with `V - E + F = 2` (Euler's formula); this is the definition used here.
-/

@[expose] public section

namespace PlaneGraph

variable {V : Type*}

/-- `G` stays connected if at most two vertices are deleted, and it has more than three vertices. -/
def ThreeConnected (G : SimpleGraph V) : Prop :=
  3 < Nat.card V ∧ ∀ S : Set V, S.ncard ≤ 2 → S.Finite → (G.induce Sᶜ).Connected

/-- A rotation system: `next d` is the edge that follows the edge `d` in the cyclic order around the
vertex `d.fst`.  (A dart is an edge with a direction, from `d.fst` to `d.snd`.) -/
structure Rotation (G : SimpleGraph V) where
  /-- the next edge around the same vertex -/
  next : Equiv.Perm G.Dart
  /-- it leaves the same vertex -/
  fst_next : ∀ d, (next d).fst = d.fst
  /-- all edges at a vertex form one cycle -/
  sameCycle : ∀ d e : G.Dart, d.fst = e.fst → next.SameCycle d e

namespace Rotation
variable {G : SimpleGraph V} (R : Rotation G)

/-- To walk around a face: go along the edge `d`, and at its end take the next edge after the one on
which we came. -/
def along (d : G.Dart) : G.Dart := R.next d.symm

/-- The set of the directed edges on the boundary walk of the face to which `d` belongs. -/
def face (d : G.Dart) : Set G.Dart := {e | ∃ k : ℕ, R.along^[k] d = e}

/-- The set of all faces, each given by its boundary walk. -/
def faces : Set (Set G.Dart) := Set.range R.face

/-- Euler's formula `V - E + F = 2`. -/
def IsPlane : Prop := Nat.card V + R.faces.ncard = G.edgeSet.ncard + 2

end Rotation

/-- A plane triangulation: a connected plane graph with at least four vertices in which every face is
bounded by a triangle. -/
structure IsTriangulation (H : SimpleGraph V) (R : Rotation H) : Prop where
  connected : H.Connected
  plane : R.IsPlane
  four : 4 ≤ Nat.card V
  triangle : ∀ d, (R.face d).ncard = 3

/-- A connected planar graph. -/
def IsConnectedPlanar (G : SimpleGraph V) : Prop := G.Connected ∧ ∃ R : Rotation G, R.IsPlane

/-- `F` is a `T`-join of `H`: `T` is the set of all vertices that lie on an odd number of edges
of `F`. -/
def IsJoin (H : SimpleGraph V) (T : Set V) (F : Set (Sym2 V)) : Prop :=
  F ⊆ H.edgeSet ∧ ∀ v, v ∈ T ↔ Odd {e ∈ F | v ∈ e}.ncard

/-- `S` is a separating triangle: three pairwise adjacent vertices whose deletion disconnects `H`. -/
def IsSeparatingTriangle (H : SimpleGraph V) (S : Set V) : Prop :=
  S.ncard = 3 ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → H.Adj x y) ∧ ¬ (H.induce Sᶜ).Connected

/-- `K` is a side of `S`: the vertex set of a component of `H - S`. -/
def IsSide (H : SimpleGraph V) (S K : Set V) : Prop :=
  ∃ c : (H.induce Sᶜ).ConnectedComponent, K = Subtype.val '' c.supp

/-- A leaf is a side of a separating triangle that contains no other side of a separating
triangle. -/
def IsLeaf (H : SimpleGraph V) (K : Set V) : Prop :=
  (∃ S, IsSeparatingTriangle H S ∧ IsSide H S K) ∧
    ∀ S K', IsSeparatingTriangle H S → IsSide H S K' → K' ⊆ K → K' = K

/-- The number of leaves all of whose vertices belong to `T`. -/
noncomputable def leavesIn (H : SimpleGraph V) (T : Set V) : ℕ := {K | IsLeaf H K ∧ K ⊆ T}.ncard

end PlaneGraph
