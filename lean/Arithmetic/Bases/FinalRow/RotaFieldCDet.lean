import Arithmetic.Bases.FinalRow.RotaFieldDef
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! A fixed design with three ordinary rows. Two columns omit the
    coordinate pair 3,4, and the remaining three use the triangle on 0,1,2. -/
open Matrix
open scoped Classical
noncomputable section
namespace Rota.Field5.Coordinate

variable {K : Type*} [Field K]
set_option maxRecDepth 4000

lemma minor {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (i : Fin (n+1))
    (h : ∀ j, A 0 j = if j = i then 1 else 0) :
    A.det = (-1) ^ i.val * (A.submatrix Fin.succ i.succAbove).det := by
  rw [Matrix.det_succ_row_zero]
  simp [h]

lemma box₀ (x y : Vec K) :
    box (coord 0) (coord 1) (coord 2) x y = x 3 * y 4 - x 4 * y 3 := by
  unfold box
  rw [minor (n:=4) _ 0 (by intro i; fin_cases i <;> rfl)]
  rw [minor (n:=3) _ 0 (by intro i; fin_cases i <;> rfl)]
  rw [minor (n:=2) _ 0 (by intro i; fin_cases i <;> rfl)]
  rw [Matrix.det_fin_two]
  change (-1:K)^0 * ((-1)^0 * ((-1)^0 * (x 3 * y 4 - x 4 * y 3))) = _
  ring

lemma box₁ (x y : Vec K) :
    box (coord 1) (coord 2) (coord 0) x y = x 3 * y 4 - x 4 * y 3 := by
  unfold box
  rw [minor (n:=4) _ 1 (by intro i; fin_cases i <;> rfl)]
  rw [minor (n:=3) _ 1 (by intro i; fin_cases i <;> rfl)]
  rw [minor (n:=2) _ 0 (by intro i; fin_cases i <;> rfl)]
  rw [Matrix.det_fin_two]
  change (-1:K)^1 * ((-1)^1 * ((-1)^0 * (x 3 * y 4 - x 4 * y 3))) = _
  ring

lemma box₂ (x y : Vec K) :
    box (coord 2) (coord 3) (coord 4) x y = x 0 * y 1 - x 1 * y 0 := by
  unfold box
  rw [minor (n:=4) _ 2 (by intro i; fin_cases i <;> rfl)]
  rw [minor (n:=3) _ 2 (by intro i; fin_cases i <;> rfl)]
  rw [minor (n:=2) _ 2 (by intro i; fin_cases i <;> rfl)]
  rw [Matrix.det_fin_two]
  change (-1:K)^2 * ((-1)^2 * ((-1)^2 * (x 0 * y 1 - x 1 * y 0))) = _
  ring

lemma box₃ (x y : Vec K) :
    box (coord 4) (coord 0) (coord 3) x y = x 1 * y 2 - x 2 * y 1 := by
  unfold box
  rw [minor (n:=4) _ 4 (by intro i; fin_cases i <;> rfl)]
  rw [minor (n:=3) _ 0 (by intro i; fin_cases i <;> rfl)]
  rw [minor (n:=2) _ 2 (by intro i; fin_cases i <;> rfl)]
  rw [Matrix.det_fin_two]
  change (-1:K)^4 * ((-1)^0 * ((-1)^2 * (x 1 * y 2 - x 2 * y 1))) = _
  ring

lemma box₄ (x y : Vec K) :
    box (coord 3) (coord 4) (coord 1) x y = x 2 * y 0 - x 0 * y 2 := by
  unfold box
  rw [minor (n:=4) _ 3 (by intro i; fin_cases i <;> rfl)]
  rw [minor (n:=3) _ 3 (by intro i; fin_cases i <;> rfl)]
  rw [minor (n:=2) _ 1 (by intro i; fin_cases i <;> rfl)]
  rw [Matrix.det_fin_two]
  change (-1:K)^3 * ((-1)^3 * ((-1)^1 * (x 0 * y 2 - x 2 * y 0))) = _
  ring

def row₀ : Perm := Equiv.ofBijective ![0,1,2,4,3] (by decide)
def row₁ : Perm := Equiv.ofBijective ![1,2,3,0,4] (by decide)
def row₂ : Perm := Equiv.ofBijective ![2,0,4,3,1] (by decide)

def design (x y z w v : Vec K) : Mat K :=
  Matrix.of ![![0,0,0,-x 4,x 3],![0,0,0,-y 4,y 3],
    ![-z 1,z 0,0,0,0],![0,-w 2,w 1,0,0],![v 2,0,-v 0,0,0]]

lemma trial_design (X : Mat K) (p : Perm) :
    trial 1 1 1 X row₀ row₁ row₂ p = design (column X (p 0)) (column X (p 1))
      (column X (p 2)) (column X (p 3)) (column X (p 4)) := by
  ext i j
  simp only [trial,Matrix.of_apply,column_one]
  fin_cases i
  · change box (coord 0) (coord 1) (coord 2) (column X (p 0)) (coord j) = _
    rw [box₀]
    fin_cases j <;> simp [coord,design]
  · change box (coord 1) (coord 2) (coord 0) (column X (p 1)) (coord j) = _
    rw [box₁]
    fin_cases j <;> simp [coord,design]
  · change box (coord 2) (coord 3) (coord 4) (column X (p 2)) (coord j) = _
    rw [box₂]
    fin_cases j <;> simp [coord,design]
  · change box (coord 4) (coord 0) (coord 3) (column X (p 3)) (coord j) = _
    rw [box₃]
    fin_cases j <;> simp [coord,design]
  · change box (coord 3) (coord 4) (coord 1) (column X (p 4)) (coord j) = _
    rw [box₄]
    fin_cases j <;> simp [coord,design]

end Rota.Field5.Coordinate
