import Arithmetic.Rank.Fittings.Graph

/-!
Building the integer frame in arbitrary characteristic. Chart.slotAt modifies
only the selector, on the row side or the column side, using a spare coordinate.
Projection containment permits independent splittings at the coordinate labels.
-/

namespace RankGap

namespace Vertex

variable {K V W U S T : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
  [AddCommGroup S] [Module K S] [AddCommGroup T] [Module K T]

def zeroPair (a : Vertex K U W) (b : Vertex K V W) : Prop :=
  (∀ x, a.L (b.Q x) = 0) ∧ (∀ x, b.L (a.Q x) = 0)

theorem zeroPair.swap {a : Vertex K U W} {b : Vertex K V W}
    (h : a.zeroPair b) : b.zeroPair a := ⟨h.2,h.1⟩

def contains (a : Vertex K U W) (b : Vertex K V W) : Prop :=
  (∀ x, a.P (b.Q x) = b.Q x) ∧ (∀ w, b.L (a.P w) = b.L w)

theorem contains_self (a : Vertex K U W) : a.contains a := by
  constructor <;> intro x <;> simp only [P, LinearMap.comp_apply, a.diag]

theorem zeroPair.restrict {a : Vertex K U W} {b : Vertex K V W}
    {c : Vertex K S W} {d : Vertex K T W}
    (h : a.zeroPair b) (ha : a.contains c) (hb : b.contains d) : c.zeroPair d := by
  constructor
  · intro y
    rw [← ha.2, ← hb.1]
    simp only [P, LinearMap.comp_apply, h.1 _, map_zero]
  · intro y
    rw [← hb.2, ← ha.1]
    simp only [P, LinearMap.comp_apply, h.2 _, map_zero]

def move (a : Vertex K V W) (f : V ≃ₗ[K] V) : Vertex K V W where
  Q := a.Q ∘ₗ f.toLinearMap
  L := f.symm.toLinearMap ∘ₗ a.L
  diag := by intro x; simp [a.diag]

theorem move_P (a : Vertex K V W) (f : V ≃ₗ[K] V) : (a.move f).P = a.P := by
  ext x
  simp [move, P]

theorem contains_move (a : Vertex K V W) (f : V ≃ₗ[K] V) :
    a.contains (a.move f) := by
  constructor <;> intro x <;> simp [move, P, a.diag]

theorem move_contains {a : Vertex K V W} {b : Vertex K U W}
    (f : V ≃ₗ[K] V) (h : a.contains b) : (a.move f).contains b := by
  unfold contains
  rw [move_P]
  exact h

def part (a : Vertex K U W) (b : Vertex K V U) : Vertex K V W where
  Q := a.Q ∘ₗ b.Q
  L := b.L ∘ₗ a.L
  diag := by intro x; simp [a.diag,b.diag]

theorem contains_part (a : Vertex K U W) (b : Vertex K V U) : a.contains (a.part b) := by
  constructor <;> intro x <;> simp [P, part, a.diag]

theorem part_zero (a : Vertex K U W) {b : Vertex K V U} {c : Vertex K S U}
    (h : b.zeroPair c) : (a.part b).zeroPair (a.part c) := by
  constructor <;> intro x <;> simp only [part, LinearMap.comp_apply, a.diag, h.1 _, h.2 _]

variable (K V) in
def half : Bool → Vertex K V (V × V)
  | false => ⟨LinearMap.inl K V V, LinearMap.fst K V V, by intro x; rfl⟩
  | true => ⟨LinearMap.inr K V V, LinearMap.snd K V V, by intro x; rfl⟩

def takeHalf (a : Vertex K (V × V) W) (h : Bool) := a.part (half K V h)

theorem takes (a : Vertex K (V × V) W) (h : Bool) :
    a.contains (a.takeHalf h) := a.contains_part _

theorem halves (a : Vertex K (V × V) W) : (a.takeHalf false).zeroPair (a.takeHalf true) :=
  a.part_zero ⟨fun _ => rfl,fun _ => rfl⟩

end Vertex

namespace Graph922

open Vertex

structure Chart (K U W : Type*) [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup W] [Module K W] where
  a : Vertex K U W
  b : Vertex K U W
  c : Vertex K U W
  e : Vertex K K W
  ab : a.zeroPair b
  ac : a.zeroPair c
  bc : b.zeroPair c
  ae : a.zeroPair e
  be : b.zeroPair e
  ce : c.zeroPair e
  out : U →ₗ[K] K
  back : K →ₗ[K] U
  cancel : ∀ x, back (out x) = 0

namespace Chart

variable {K U W V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
  (F : Chart K U W)

def combine {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (X Y Z : M →ₗ[K] N) (z : Vec) : M →ₗ[K] N :=
  z.1 • X + z.2.1 • Y + z.2.2 • Z

theorem combine_apply {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N]
    (X Y Z : M →ₗ[K] N) (z : Vec) (v : M) :
    combine X Y Z z v = z.1 • X v + z.2.1 • Y v + z.2.2 • Z v := rfl

def col (z : Vec) := combine F.a.Q F.b.Q F.c.Q z
def row (z : Vec) := combine F.a.L F.b.L F.c.L z

theorem evaluate (y x : Vec) (v : U) : F.row y (F.col x v) = dot y x • v := by
  simp only [row, col, combine_apply, map_add, map_zsmul, F.a.diag, F.b.diag, F.c.diag,
    F.ab.1 _, F.ab.2 _, F.ac.1 _, F.ac.2 _, F.bc.1 _, F.bc.2 _, smul_zero, zero_add,
    add_zero, dot, add_smul, mul_smul]
  rw [smul_comm x.1 y.1, smul_comm x.2.1 y.2.1, smul_comm x.2.2 y.2.2]

theorem spare_col (x : Vec) (v : U) : F.e.L (F.col x v) = 0 := by
  simp only [col, combine_apply, map_add, map_zsmul, F.ae.2 _, F.be.2 _, F.ce.2 _,
    smul_zero, zero_add]

theorem spare_row (x : Vec) (v : K) : F.row x (F.e.Q v) = 0 := by
  simp only [row, combine_apply, F.ae.1 _, F.be.1 _, F.ce.1 _, smul_zero, zero_add]

def column (l : Slot) := F.col (data l).1 +
  if l = .inr .u then F.e.Q ∘ₗ F.out else 0
def form (l : Slot) := F.row (data l).2 +
  if l = .inr .u then F.back ∘ₗ F.e.L else 0

theorem evaluate_slot (l m : Slot) (v : U) :
    F.form l (F.column m v) = dot (data l).2 (data m).1 • v := by
  unfold form column
  split <;> split <;>
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add,
      map_zero, F.evaluate, F.spare_col, F.spare_row, F.e.diag, F.cancel, add_zero]

theorem data_diag (l : Slot) : dot (data l).2 (data l).1 = 1 := by
  rcases l with i|j
  · exact (by decide : ∀ i : Axis, dot (data (.inl i)).2 (data (.inl i)).1 = 1) i
  · cases j <;> decide

def slotAt (l : Slot) : Vertex K U W where
  Q := F.column l
  L := F.form l
  diag := by intro x; rw [F.evaluate_slot, data_diag, one_smul]

theorem slot_zero {l m : Slot} (h : orth l m = true) :
    (F.slotAt l).zeroPair (F.slotAt m) := by
  unfold orth at h
  obtain ⟨a,b⟩ := of_decide_eq_true h
  constructor <;> intro v <;> simp only [slotAt, F.evaluate_slot, a, b, zero_smul]

theorem slot_outside (d : Vertex K V W) (a : F.a.zeroPair d)
    (b : F.b.zeroPair d) (c : F.c.zeroPair d) (e : F.e.zeroPair d) (l : Slot) :
    (F.slotAt l).zeroPair d := by
  constructor
  · intro x
    change F.form l (d.Q x) = 0
    unfold form
    split <;> simp only [row, combine_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.zero_apply, a.1 _, b.1 _, c.1 _, e.1 _, smul_zero, map_zero, zero_add]
  · intro x
    change d.L (F.column l x) = 0
    unfold column
    split <;> simp only [col, combine_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.zero_apply, map_add, map_zsmul, a.2 _, b.2 _, c.2 _, e.2 _, smul_zero,
      map_zero, zero_add]

theorem projection0 : F.slotAt (.inl 0) = F.a := by
  simp [slotAt, column, form, row, col, combine, data]
theorem projection1 : F.slotAt (.inl 1) = F.b := by
  simp [slotAt, column, form, row, col, combine, data]
theorem projection2 : F.slotAt (.inl 2) = F.c := by
  simp [slotAt, column, form, row, col, combine, data]

theorem selector_col (v : U) :
    (F.slotAt (.inr .u)).Q v = F.a.Q v + F.b.Q v - F.c.Q v + F.e.Q (F.out v) := by
  simp [slotAt, column, col, combine, data, sub_eq_add_neg]

theorem selector_row (w : W) :
    (F.slotAt (.inr .u)).L w = F.a.L w + F.b.L w + F.c.L w + F.back (F.e.L w) := by
  simp [slotAt, form, row, combine, data]

end Chart
end Graph922
end RankGap
