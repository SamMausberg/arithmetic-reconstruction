import Arithmetic.Rank.Fittings.UpperFrame

/-!
The four coordinate axes, the spare coordinate, and all frame vertices.
The three defect identities in Model are proved by explicit permutations
in later files. They are exactly the remaining conditions on the tests.
-/

namespace RankGap

namespace Vertex

variable {K V W U : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]

theorem zeroPair.moveL {a : Vertex K U W} {b : Vertex K V W}
    (h : a.zeroPair b) (f : U ≃ₗ[K] U) : (a.move f).zeroPair b :=
  h.restrict (a.contains_move f) b.contains_self

theorem zeroPair.moveR {a : Vertex K U W} {b : Vertex K V W}
    (h : a.zeroPair b) (f : V ≃ₗ[K] V) : a.zeroPair (b.move f) :=
  h.restrict a.contains_self (b.contains_move f)

end Vertex

namespace Graph922

open Vertex Letter

abbrev World (K V : Type*) := (Four → V × V) × K

noncomputable section

variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V]

def plane (i : Four) : Vertex K (V × V) (World K V) where
  Q := (LinearMap.single K (fun _ : Four => V × V) i).prod 0
  L := LinearMap.proj i ∘ₗ LinearMap.fst K (Four → V × V) K
  diag := by
    intro x
    change (Pi.single i x : Four → V × V) i = x
    rw [Pi.single_eq_same]

def spare : Vertex K K (World K V) where
  Q := LinearMap.inr K (Four → V × V) K
  L := LinearMap.snd K (Four → V × V) K
  diag := by intro x; rfl

theorem planes (i j : Four) (h : i ≠ j) : (plane K V i).zeroPair (plane K V j) := by
  constructor
  · intro x
    change (Pi.single j x : Four → V × V) i = 0; simp [h]
  · intro x
    change (Pi.single i x : Four → V × V) j = 0; simp [Ne.symm h]

theorem spare_plane (i : Four) : (spare K V).zeroPair (plane K V i) :=
  ⟨fun _ => rfl,fun _ => rfl⟩

def anchor (a : Coord) : Vertex K V (World K V) := (plane K V a.1).takeHalf a.2

theorem anchors_zero (a b : Coord) (h : a ≠ b) :
    (anchor K V a).zeroPair (anchor K V b) := by
  rcases a with ⟨i,l⟩
  rcases b with ⟨j,r⟩
  by_cases e : i = j
  · subst j
    cases l <;> cases r
    · exact (h rfl).elim
    · exact (plane K V i).halves
    · exact (plane K V i).halves.swap
    · exact (h rfl).elim
  · exact (planes K V i j e).restrict (takes _ l) (takes _ r)

theorem spare_anchor (a : Coord) : (spare K V).zeroPair (anchor K V a) :=
  (spare_plane K V a.1).restrict (contains_self _) (takes _ a.2)

structure Model where
  g : Letter → (V × V) ≃ₗ[K] (V × V)
  refEq : g ref = LinearEquiv.refl K _
  flipEq : g R = LinearEquiv.prodComm K V V
  rowFix : Letter → K →ₗ[K] (V × V)
  colFix : Letter → (V × V) →ₗ[K] K
  f : Case → (V × V) →ₗ[K] K
  h : Case → K →ₗ[K] (V × V)
  diagonal : ∀ t x,
    (g (triple t).1).symm ((g (triple t).2.1).symm (g (triple t).2.2 x)) +
      h t (f t x) = x
  rowLaw : ∀ t x,
    g (triple t).1 x - (g (triple t).2.1).symm (g (triple t).2.2 x) +
      rowFix (triple t).2.1 (f t x) = 0
  colLaw : ∀ t x,
    x - (g (triple t).1).symm ((g (triple t).2.1).symm (g (triple t).2.2 x)) +
      h t (colFix (triple t).2.2 x) = 0

namespace Model

variable {K V} (M : Model K V)

def negated (i : Letter) := (M.g i).trans (LinearEquiv.neg K)

/-- Frame-coordinate order on x and y is source, auxiliary, target.
On z it is source, target, auxiliary. -/
def big (s : Side) (i : Letter) : Chart K (V × V) (World K V) :=
  match s with
  | .x =>
    { a := plane K V 0
      b := plane K V 3
      c := (plane K V 1).move (M.negated i)
      e := spare K V
      ab := planes K V 0 3 (by decide)
      ac := (planes K V 0 1 (by decide)).moveR _
      bc := (planes K V 3 1 (by decide)).moveR _
      ae := (spare_plane K V 0).swap
      be := (spare_plane K V 3).swap
      ce := (spare_plane K V 1).swap.moveL _
      out := 0
      back := 0
      cancel := by intro x; rfl }
  | .y =>
    { a := plane K V 1
      b := plane K V 3
      c := (plane K V 2).move (M.negated i)
      e := spare K V
      ab := planes K V 1 3 (by decide)
      ac := (planes K V 1 2 (by decide)).moveR _
      bc := (planes K V 3 2 (by decide)).moveR _
      ae := (spare_plane K V 1).swap
      be := (spare_plane K V 3).swap
      ce := (spare_plane K V 2).swap.moveL _
      out := 0
      back := M.rowFix i
      cancel := by intro x; exact map_zero _ }
  | .z =>
    { a := plane K V 0
      b := (plane K V 2).move (M.negated i)
      c := (plane K V 3).move (LinearEquiv.neg K)
      e := spare K V
      ab := (planes K V 0 2 (by decide)).moveR _
      ac := (planes K V 0 3 (by decide)).moveR _
      bc := ((planes K V 2 3 (by decide)).moveL _).moveR _
      ae := (spare_plane K V 0).swap
      be := (spare_plane K V 2).swap.moveL _
      ce := (spare_plane K V 3).swap.moveL _
      out := M.colFix i
      back := 0
      cancel := by intro x; rfl }

def fineLetter (flip : Bool) := if flip then R else ref

def small (flip h : Bool) : Chart K V (World K V) where
  a := anchor K V (1,h)
  b := anchor K V (3,false)
  c := (anchor K V (2,target flip h)).move (LinearEquiv.neg K)
  e := spare K V
  ab := anchors_zero K V _ _ (by simp)
  ac := (anchors_zero K V _ _ (by simp)).moveR _
  bc := (anchors_zero K V _ _ (by simp)).moveR _
  ae := (spare_anchor K V _).swap
  be := (spare_anchor K V _).swap
  ce := (spare_anchor K V _).swap.moveL _
  out := 0
  back := (half K V h).L ∘ₗ M.rowFix (fineLetter flip)
  cancel := by intro x; exact map_zero _

theorem big_out (s : Side) (i : Letter) (l : Slot) :
    ((M.big s i).slotAt l).zeroPair (plane K V (exterior s)) := by
  apply Chart.slot_outside
  · cases s
    · exact planes K V 0 2 (by decide)
    · exact planes K V 1 0 (by decide)
    · exact planes K V 0 1 (by decide)
  · cases s
    · exact planes K V 3 2 (by decide)
    · exact planes K V 3 0 (by decide)
    · exact (planes K V 2 1 (by decide)).moveL _
  · cases s
    · exact (planes K V 1 2 (by decide)).moveL _
    · exact (planes K V 2 0 (by decide)).moveL _
    · exact (planes K V 3 1 (by decide)).moveL _
  · cases s <;> exact spare_plane K V _

theorem small_out (flip h : Bool) (l : Slot) (j : Fin 5) :
    ((M.small flip h).slotAt l).zeroPair (anchor K V (other flip h j)) := by
  have ne : ∀ f h i j, subaxis f h i ≠ other f h j := by decide
  apply Chart.slot_outside
  · exact anchors_zero K V _ _ (ne flip h 0 j)
  · exact anchors_zero K V _ _ (ne flip h 1 j)
  · exact (anchors_zero K V _ _ (ne flip h 2 j)).moveL _
  · exact spare_anchor K V _

theorem big_anchors (s : Side) (i : Letter) (j : Axis) (h : Bool) :
    ((M.big s i).slotAt (.inl j)).contains (anchor K V (axisAt s j,h)) := by
  have all : ∀ k : Axis, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases all j with rfl | rfl | rfl
  · rw [Chart.projection0]
    cases s <;> exact takes _ h
  · rw [Chart.projection1]
    cases s
    · exact takes _ h
    · exact takes _ h
    · exact move_contains _ (takes _ h)
  · rw [Chart.projection2]
    cases s <;> exact move_contains _ (takes _ h)

theorem small_anchors (flip h : Bool) (j : Axis) :
    ((M.small flip h).slotAt (.inl j)).contains (anchor K V (subaxis flip h j)) := by
  have all : ∀ k : Axis, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases all j with rfl | rfl | rfl
  · rw [Chart.projection0]
    exact contains_self _
  · rw [Chart.projection1]
    exact contains_self _
  · rw [Chart.projection2]
    exact move_contains _ (contains_self _)

end Model

end
end Graph922
end RankGap
