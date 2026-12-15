import Arithmetic.Bases.FinalRow.RotaGPBasic

open Matrix Module Submodule Set
open scoped Classical

noncomputable section
namespace Rota.Field5.GP

variable {K : Type*} [Field K]

/-! Elementary bivector calculus on four coordinates. -/

abbrev Quad (K : Type*) := Row → K
abbrev Six (K : Type*) := Fin 6 → K

def key : Fin 6 → Row × Row := ![(0,1), (0,2), (0,3), (2,3), (3,1), (1,2)]

def wedge (x y : Quad K) : Six K :=
  fun k ↦ x (key k).1 * y (key k).2 - y (key k).1 * x (key k).2

def form4 (x y z w : Quad K) := (Matrix.of ![x, y, z, w]).det

lemma wedge_flip (x y : Quad K) : wedge y x = -wedge x y := by
  ext
  simp [wedge]

private lemma all_keys : ∀ i j : Row, i = j ∨
    (∃ k, key k = (i,j)) ∨ (∃ k, key k = (j,i)) := by decide +kernel

lemma wedge_zero {x y : Quad K} (h : wedge x y = 0) (i j : Row) :
    x i * y j - y i * x j = 0 := by
  rcases all_keys i j with rfl | ⟨k,hk⟩ | ⟨k,hk⟩
  · ring
  · simpa [wedge,hk] using congrFun h k
  · have h' : x j * y i - y j * x i = 0 := by simpa [wedge,hk] using congrFun h k
    rw [← neg_eq_zero, ← h']
    ring

private lemma contraction {x y a b c d : Quad K} {s t : K}
    (h : s • wedge a b + t • wedge c d = wedge x y) (i : Row) :
    x i • y - y i • x = s • (a i • b - b i • a) + t • (c i • d - d i • c) := by
  ext j
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases all_keys i j with rfl | ⟨k,hk⟩ | ⟨k,hk⟩
  · ring
  · simpa [wedge, hk] using (congrFun h k).symm
  · have h' : s * (a j * b i - b j * a i) + t * (c j * d i - d j * c i) =
        x j * y i - y j * x i := by simpa [wedge,hk] using congrFun h k
    calc
      _ = -(x j * y i - y j * x i) := by ring
      _ = _ := by rw [← h']; ring

lemma wedge_mem {x y a b c d : Quad K} {s t : K}
    (hn : wedge x y ≠ 0) (h : s • wedge a b + t • wedge c d = wedge x y)
    (U : Submodule K (Quad K)) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U) :
    x ∈ U ∧ y ∈ U := by
  have hU (i : Row) : x i • y - y i • x ∈ U := by
    rw [contraction h i]
    exact add_mem (U.smul_mem _ (sub_mem (U.smul_mem _ hb) (U.smul_mem _ ha)))
      (U.smul_mem _ (sub_mem (U.smul_mem _ hd) (U.smul_mem _ hc)))
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
  let i := (key k).1
  let j := (key k).2
  change x i * y j - y i * x j ≠ 0 at hk
  constructor
  · rw [← U.smul_mem_iff hk]
    convert sub_mem (U.smul_mem (x j) (hU i)) (U.smul_mem (x i) (hU j)) using 1
    ext
    simp
    ring
  · rw [← U.smul_mem_iff hk]
    convert sub_mem (U.smul_mem (y j) (hU i)) (U.smul_mem (y i) (hU j)) using 1
    ext
    simp
    ring

lemma wedge_mem_of_smul {x y a b : Quad K} {s : K}
    (hn : wedge x y ≠ 0) (h : s • wedge a b = wedge x y)
    (U : Submodule K (Quad K)) (ha : a ∈ U) (hb : b ∈ U) : x ∈ U ∧ y ∈ U :=
  wedge_mem hn (show s • wedge a b + (0 : K) • wedge a b = wedge x y by
    rw [zero_smul,add_zero,h]) U ha hb ha hb

def mix (a b : Six K) :=
  a 0 * b 3 + a 1 * b 4 + a 2 * b 5 + a 3 * b 0 + a 4 * b 1 + a 5 * b 2

def rel (a : Six K) := a 0 * a 3 + a 1 * a 4 + a 2 * a 5

private lemma wedge_show (x y : Quad K) : wedge x y =
    ![x 0 * y 1 - y 0 * x 1, x 0 * y 2 - y 0 * x 2, x 0 * y 3 - y 0 * x 3,
      x 2 * y 3 - y 2 * x 3, x 3 * y 1 - y 3 * x 1, x 1 * y 2 - y 1 * x 2] := by
  ext i
  fin_cases i <;> rfl

lemma rel_wedge (x y : Quad K) : rel (wedge x y) = 0 := by
  rw [wedge_show]
  simp [rel]
  ring

lemma rel_add (a b : Six K) (s t : K) :
    rel (s • a + t • b) = s*s*rel a + t*t*rel b + s*t*mix a b := by
  simp [rel,mix]
  ring

set_option maxHeartbeats 500000 in
lemma form4_eq (x y z w : Quad K) :
    form4 x y z w = mix (wedge x y) (wedge z w) := by
  unfold form4
  rw [wedge_show,wedge_show,Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four,Matrix.det_fin_three]
  change
    (-1 : K)^0 * x 0 * (y 1 * z 2 * w 3 - y 1 * z 3 * w 2 -
      y 2 * z 1 * w 3 + y 2 * z 3 * w 1 + y 3 * z 1 * w 2 - y 3 * z 2 * w 1) +
    (-1 : K)^1 * x 1 * (y 0 * z 2 * w 3 - y 0 * z 3 * w 2 -
      y 2 * z 0 * w 3 + y 2 * z 3 * w 0 + y 3 * z 0 * w 2 - y 3 * z 2 * w 0) +
    (-1 : K)^2 * x 2 * (y 0 * z 1 * w 3 - y 0 * z 3 * w 1 -
      y 1 * z 0 * w 3 + y 1 * z 3 * w 0 + y 3 * z 0 * w 1 - y 3 * z 1 * w 0) +
    (-1 : K)^3 * x 3 * (y 0 * z 1 * w 2 - y 0 * z 2 * w 1 -
      y 1 * z 0 * w 2 + y 1 * z 2 * w 0 + y 2 * z 0 * w 1 - y 2 * z 1 * w 0) = _
  simp [mix]
  ring

lemma wedge_pencil {x y a b c d : Quad K} {s t : K}
    (hd : form4 a b c d ≠ 0) (h : s • wedge a b + t • wedge c d = wedge x y) :
    s = 0 ∨ t = 0 := by
  have hz := rel_wedge x y
  rw [← h, rel_add, rel_wedge, rel_wedge, ← form4_eq, mul_zero, mul_zero,
    add_zero, zero_add] at hz
  exact mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hd)

end Rota.Field5.GP
