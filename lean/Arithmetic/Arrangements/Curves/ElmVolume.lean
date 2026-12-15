import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Dimension.Finite
open Module Matrix

/-! Determinants of finite modules over a domain. The construction
works in the presence of torsion and needs no exterior-algebra package. -/
noncomputable section
namespace Elm.Volume
open LinearMap
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}

def grid (b : Fin n → M →ₗ[R] R) (x : Fin n → M) : Matrix (Fin n) (Fin n) R :=
  Matrix.of (fun i j => b i (x j))

def content (b : Fin n → M →ₗ[R] R) : Ideal R :=
  Ideal.span (Set.range (fun x => (grid b x).det))

theorem member (b : Fin n → M →ₗ[R] R) (x : Fin n → M) :
    (grid b x).det ∈ content b :=
  Ideal.subset_span ⟨x,rfl⟩

def Full (b : Fin n → M →ₗ[R] R) : Prop :=
  ∃ d : R, d ≠ 0 ∧ ∀ f : M →ₗ[R] R, ∃ a : Fin n → R, ∀ z, d * f z = ∑ i, a i * b i z

def Carries (M : Type) [AddCommGroup M] [Module R M] (n : ℕ) (I : Ideal R) : Prop :=
  ∃ b : Fin n → M →ₗ[R] R, Full b ∧ content b = I

def Positive (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ) : Prop :=
  ∃ (b : Fin n → M →ₗ[R] R) (x : Fin n → M), (grid b x).det ≠ 0

theorem full_of_max {b : Fin n → M →ₗ[R] R} {x : Fin n → M} (hx : (grid b x).det ≠ 0)
    (hm : ¬Positive R M (n+1)) : Full b := by
  refine ⟨(grid b x).det,hx,?_⟩
  intro f
  let c : Fin (n+1) → M →ₗ[R] R := Fin.cons f b
  let u (z : M) : Fin (n+1) → M := Fin.cons z x
  let Δ (i : Fin (n+1)) := ((grid c (u 0)).submatrix i.succAbove Fin.succ).det
  have hd (z : M) (i : Fin (n+1)) :
      ((grid c (u z)).submatrix i.succAbove Fin.succ).det = Δ i := by
    apply congrArg Matrix.det
    ext k l
    simp only [grid,Matrix.submatrix_apply,Matrix.of_apply,u,Fin.cons_succ]
  have he : Δ 0 = (grid b x).det := by
    apply congrArg Matrix.det
    ext k l
    simp only [grid,Matrix.submatrix_apply,Matrix.of_apply,c,u,Fin.cons_succ,Fin.zero_succAbove]
  refine ⟨fun i => -((-1:R) ^ (i.succ : ℕ) * Δ i.succ),fun z => ?_⟩
  have hz : (grid c (u z)).det = 0 := by_contradiction fun h => hm ⟨c,u z,h⟩
  rw [det_succ_column_zero,Fin.sum_univ_succ] at hz
  simp only [hd,he,Fin.val_zero,pow_zero,one_mul] at hz
  have hb : grid c (u z) 0 0 = f z := rfl
  have hc (i : Fin n) : grid c (u z) i.succ 0 = b i z := by
    simp only [grid,c,u,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ]
  rw [hb,mul_comm (f z)] at hz
  rw [eq_neg_of_add_eq_zero_left hz,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hc]; ring

variable [IsDomain R] [Module.Finite R M]

theorem positive_bound (h : Positive R M n) : n ≤ finrank R M := by
  obtain ⟨b,x,hx⟩ := h
  have hi : LinearIndependent R x :=
    LinearIndependent.of_comp (LinearMap.pi b) (linearIndependent_cols_of_det_ne_zero hx)
  simpa using hi.fintype_card_le_finrank

theorem choose (R M : Type) [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] : ∃ (n : ℕ) (I : Ideal R), I ≠ ⊥ ∧ Carries M n I := by
  classical
  let n := Nat.findGreatest (Positive R M) (finrank R M)
  have hz : Positive R M 0 := ⟨Fin.elim0,Fin.elim0,by simp⟩
  have hm : ¬ Positive R M (n+1) := by
    intro h
    exact Nat.not_succ_le_self n (Nat.le_findGreatest (positive_bound h) h)
  obtain ⟨b,x,hx⟩ := (show Positive R M n from Nat.findGreatest_spec (Nat.zero_le _) hz)
  refine ⟨n,content b,?_,b,full_of_max hx hm,rfl⟩
  intro ht
  have h := member b x
  rw [ht,Ideal.mem_bot] at h
  exact hx h

end Elm.Volume
