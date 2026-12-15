import Arithmetic.Bases.FinalRow.RotaFieldFormDef

/-! Evaluate small integer coefficient arrays on a pair of matrices.
    Relabeling both matrices just relabels the coefficients inversely. -/
open Matrix
open scoped Classical
noncomputable section
namespace Rota.Field5.Cert

variable {K : Type*} [Field K]

abbrev Coeff := Bool → Idx → Idx → ℤ

def split : Coeff
  | false => ![![0,0,0,0,0],
                   ![0,0,0,0,0],
                   ![1,1,0,0,-2],
                   ![1,1,0,0,-2],
                   ![-2,-2,0,0,4]]
  | true => ![![0,0,0,0,0],
                   ![0,0,0,0,0],
                   ![1,1,0,0,6],
                   ![1,1,0,0,6],
                   ![-2,-2,0,0,0]]

def cycle : Coeff
  | false => ![![2,1,0,-3,0],
                   ![0,0,0,0,0],
                   ![1,0,0,-1,0],
                   ![0,0,0,0,0],
                   ![-3,-1,0,4,0]]
  | true => ![![0,1,0,-3,0],
                   ![0,0,0,0,0],
                   ![1,0,0,-1,0],
                   ![0,0,0,0,0],
                   ![-3,-1,0,-4,0]]

def value (A B : Mat K) (w : Coeff) : K :=
  ∑ i, ∑ j, ((w false i j : K) * (A i i * B j j) + (w true i j : K) * (A i j * B j i))

lemma split_eq (A B : Mat K) : value A B split = sForm A B := by
  simp [value,split,Fin.sum_univ_five,sForm]
  ring

lemma cycle_eq (A B : Mat K) : value A B cycle = tForm A B := by
  simp [value,cycle,Fin.sum_univ_five,tForm]
  ring

def act (p : Perm) (w : Coeff) : Coeff := fun b i j ↦ w b (p i) (p j)

lemma reindex (p : Perm) (f : Idx → Idx → K) :
    ∑ i, ∑ j, f (p i) (p j) = ∑ i, ∑ j, f i j := by
  simp_rw [Equiv.sum_comp p (f _)]
  exact Equiv.sum_comp p (fun i ↦ ∑ j, f i j)

lemma act_eq (A B : Mat K) (p : Perm) (w : Coeff) :
    value A B (act p w) = value (A.submatrix p.symm p.symm) (B.submatrix p.symm p.symm) w := by
  unfold value
  conv_rhs => rw [← reindex p]
  simp only [act,Matrix.submatrix_apply,Equiv.symm_apply_apply]

structure Item where
  scale : ℤ
  cyclic : Bool
  perm : Perm

def source (i : Item) : Coeff := if i.cyclic then cycle else split

def coeffs : List Item → Coeff
  | [] => fun _ _ _ ↦ 0
  | i :: v => fun b j k ↦ i.scale * (act i.perm (source i)) b j k + coeffs v b j k

lemma step (A B : Mat K) (i : Item) (v : List Item) :
    value A B (coeffs (i :: v)) =
      (i.scale : K) * value A B (act i.perm (source i)) + value A B (coeffs v) := by
  simp only [value,coeffs,Int.cast_add,Int.cast_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ ↦ Finset.sum_congr rfl (fun k _ ↦ ?_))
  ring

theorem zero {A B : Mat K}
    (hs : ∀ p : Perm, sForm (A.submatrix p p) (B.submatrix p p) = 0)
    (ht : ∀ p : Perm, tForm (A.submatrix p p) (B.submatrix p p) = 0)
    (v : List Item) : value A B (coeffs v) = 0 := by
  induction v with
  | nil => simp [value,coeffs]
  | cons i v ih =>
    rw [step,ih,act_eq,source]
    split
    · rw [cycle_eq,ht,mul_zero,zero_add]
    · rw [split_eq,hs,mul_zero,zero_add]

end Rota.Field5.Cert
