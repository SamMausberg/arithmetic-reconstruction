import Arithmetic.Rank.Orientation.RigInterface

/-! The simultaneous positive realization of all oriented frame labels. -/

namespace RankGap.Transfer.Rig

open Graph922 Vertex

variable {I : Type*} [DecidableEq I] (K V : Type*)
  [Field K] [AddCommGroup V] [Module K V]

noncomputable section

def axis (i : Option I) : Vertex K V (Option I → V) := coordinate K V i

theorem axis_off {i j : Option I} (h : i ≠ j) (x : V) :
    (axis K V i).L ((axis K V j).Q x) = 0 := by
  change (Pi.single j x : Option I → V) i = 0
  simp [h]

def row (i j : Option I) (h : i ≠ j) : Vertex K V (Option I → V) where
  Q := (axis K V i).Q
  L := (axis K V i).L + (axis K V j).L
  diag := by
    intro x
    rw [LinearMap.add_apply, Vertex.diag, axis_off K V (Ne.symm h), add_zero]

def column (i j : Option I) (h : i ≠ j) : Vertex K V (Option I → V) where
  Q := (axis K V i).Q - (axis K V j).Q
  L := (axis K V i).L
  diag := by
    intro x
    rw [LinearMap.sub_apply, map_sub, Vertex.diag, axis_off K V h, sub_zero]

def blockQ (i j : I) := Chart.combine
  (axis K V (some i)).Q (axis K V (some j)).Q (axis K V none).Q

def blockL (i j : I) := Chart.combine
  (axis K V (some i)).L (axis K V (some j)).L (axis K V none).L

theorem evaluation (i j : I) (h : i ≠ j) (y x : Vec) (v : V) :
    blockL K V i j y (blockQ K V i j x v) = dot y x • v := by
  have o : some i ≠ some j := by simp [h]
  simp only [blockL, blockQ, Chart.combine_apply, map_add, map_zsmul, Vertex.diag,
    axis_off K V o, axis_off K V (Ne.symm o), axis_off K V (Option.some_ne_none _),
    axis_off K V (Ne.symm (Option.some_ne_none _)), smul_zero, zero_add, add_zero,
    dot, add_smul, mul_smul]
  rw [smul_comm x.1 y.1, smul_comm x.2.1 y.2.1, smul_comm x.2.2 y.2.2]

def realization (i j : I) (h : i ≠ j) (l : Slot) : Vertex K V (Option I → V) where
  Q := blockQ K V i j (data l).1
  L := blockL K V i j (data l).2
  diag := by intro x; rw [evaluation K V i j h, Chart.data_diag, one_smul]

def real : RigNode I → Vertex K V (Option I → V)
  | .anchor i => axis K V i
  | .R i j => if h : i = j then axis K V i else row K V i j h
  | .C i j => if h : i = j then axis K V i else column K V i j h
  | .other i j b => if h : i = j then axis K V none else realization K V i j h (.inr b)

theorem realR {i j : Option I} (h : i ≠ j) : real K V (.R i j) = row K V i j h := by
  simp [real,h]

theorem realC {i j : Option I} (h : i ≠ j) : real K V (.C i j) = column K V i j h := by
  simp [real,h]

theorem vertex_eq {W : Type*} [AddCommGroup W] [Module K W]
    (a b : Vertex K V W) (q : a.Q = b.Q) (l : a.L = b.L) : a = b := by
  cases a; cases b; simp_all

set_option maxHeartbeats 1000000 in
theorem real_slot {i j : I} (h : i ≠ j) (l : Slot) :
    real K V (rigSlot i j l) = realization K V i j h l := by
  rcases l with a|b
  · have all : ∀ a : Axis, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    rcases all a with rfl | rfl | rfl <;> apply vertex_eq <;>
      simp [real, rigSlot, realization, blockQ, blockL, Chart.combine, data, atAxis]
  · cases b <;>
      simp [rigSlot, real, h, Ne.symm h, realization, blockQ, blockL, row, column,
        Chart.combine, data, sub_eq_add_neg, add_comm]

theorem real_inside {i j : I} (h : i ≠ j) {l m : Slot} (o : orth l m = true) :
    (real K V (rigSlot i j l)).apart (real K V (rigSlot i j m)) := by
  rw [real_slot K V h,real_slot K V h]
  unfold orth at o
  obtain ⟨a,b⟩ := of_decide_eq_true o
  constructor <;> intro x <;> simp only [realization, evaluation K V i j h, a, b, zero_smul]

theorem real_outside {i j k : I} (h : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (l : Slot) :
    (real K V (rigSlot i j l)).apart (real K V (.anchor (some k))) := by
  rw [real_slot K V h]
  have ki : some k ≠ some i := by simp [Ne.symm ik]
  have kj : some k ≠ some j := by simp [Ne.symm jk]
  constructor
  · intro x
    simp only [real, realization, blockL, Chart.combine_apply, axis_off K V (Ne.symm ki),
      axis_off K V (Ne.symm kj), axis_off K V (Ne.symm (Option.some_ne_none _)),
      smul_zero, zero_add]
  · intro x
    simp only [real, realization, blockQ, Chart.combine_apply, map_add, map_zsmul,
      axis_off K V ki, axis_off K V kj, axis_off K V (Option.some_ne_none _),
      smul_zero, zero_add]

theorem ban_zero {a b : RigNode I} (h : RigBan a b) :
    (real K V a).apart (real K V b) := by
  cases h with
  | anchor i j ne => exact ⟨axis_off K V ne,axis_off K V (Ne.symm ne)⟩
  | inside _ _ ne _ _ o => exact real_inside K V ne o
  | outside _ _ _ ij ik jk a => exact real_outside K V ij ik jk a

theorem real_matches : Matches (rigGraph I) (real K V) := by
  classical
  intro i j ne n
  by_cases b : RigBan i j
  · exact (ban_zero K V b).1
  by_cases c : RigBan j i
  · exact (ban_zero K V c).2
  exact (n ⟨ne,b,c⟩).elim

end

omit [DecidableEq I] in
theorem ban_distinct {a b : RigNode I} (h : RigBan a b) : a ≠ b := by
  classical
  intro e
  subst b
  have bad := (ban_zero ℚ ℚ h).1 1
  rw [Vertex.diag] at bad
  exact one_ne_zero bad

end RankGap.Transfer.Rig
