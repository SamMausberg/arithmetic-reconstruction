import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Abel

/-!
# Restriction and gluing of contraction modules

The first argument takes two-row surjectivity and the intertwining
equations as hypotheses. The second checks how the elementary shear on
the space of rows implements a genuine transposition of two columns.
-/

namespace Places16

section Rows

variable {K : Type*} [Field K] {ι A B : Type*}

def TwoRows (C : A → ι → ι → K) : Prop :=
  ∀ i j, i ≠ j → ∀ u v, u j = v i → ∃ a, C a i = u ∧ C a j = v

/-- Symmetry and two full rows force the covector block to be scalar.
No restriction on the characteristic is needed. -/
theorem scalar_from_rows [Nontrivial ι]
    (C : A → ι → ι → K) (D : B → ι → ι → K)
    (full : TwoRows C)
    (symm : ∀ b i j, D b i j = D b j i)
    (S : A → B) (T : (ι → K) →ₗ[K] (ι → K))
    (inter : ∀ a i, T (C a i) = D (S a) i) :
    ∃ c : K, (∀ u, T u = c • u) ∧ (∀ a i, D (S a) i = c • C a i) := by
  classical
  have test (i j : ι) (ne : i ≠ j) (u v : ι → K) (eq : u j = v i) :
      T u j = T v i := by
    obtain ⟨a,r,s⟩ := full i j ne u v eq
    rw [← r, ← s, inter, inter, symm]
  let e (i : ι) (j : ι) : K := if i = j then 1 else 0
  obtain ⟨o⟩ := (inferInstance : Nonempty ι)
  let c := T (e o) o
  have diag (i : ι) : T (e i) i = c := by
    by_cases hi : o = i
    · subst i
      rfl
    · exact test o i hi (e i) (e o) (by simp [e])
  have scalar (u : ι → K) : T u = c • u := by
    ext j
    obtain ⟨i,ne⟩ := exists_ne j
    rw [test i j ne u ((u j) • e i) (by simp [e]), map_smul, Pi.smul_apply,
      diag, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  exact ⟨c, scalar, fun a i => by rw [← inter, scalar]⟩

/-- A row space not contained, even up to a nonzero scalar, in the
target has no nonzero intertwiner of the indicated kind. -/
theorem zero_between [Nontrivial ι] [Zero B]
    (C : A → ι → ι → K) (D : B → ι → ι → K)
    (full : TwoRows C) (symm : ∀ b i j, D b i j = D b j i)
    (det : ∀ b, (∀ i, D b i = 0) → b = 0)
    (sep : ∃ a, ∀ c : K, c ≠ 0 → ∀ b, ¬∀ i, D b i = c • C a i)
    (S : A → B) (T : (ι → K) →ₗ[K] (ι → K))
    (inter : ∀ a i, T (C a i) = D (S a) i) :
    T = 0 ∧ ∀ a, S a = 0 := by
  obtain ⟨c,scalar,action⟩ := scalar_from_rows C D full symm S T inter
  obtain ⟨a,ha⟩ := sep
  have hc : c = 0 := by
    by_contra ne
    exact ha c ne (S a) (action a)
  subst c
  constructor
  · exact LinearMap.ext fun u => by simpa using scalar u
  · exact fun x => det _ fun i => by simpa using action x i

/-- Every symmetric rank-one matrix is a scalar times an outer
product, without extracting a square root. -/
theorem symmetric_rank_one (u x : ι → K) (hx : x ≠ 0) (hu : u ≠ 0)
    (symm : ∀ i j, u i * x j = u j * x i) :
    ∃ c : K, c ≠ 0 ∧ ∀ i j, u i * x j = c * x i * x j := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have hi' : x i ≠ 0 := hi
  have eq (j : ι) : u j = u i / x i * x j := by
    rw [div_mul_eq_mul_div, eq_div_iff hi']
    exact symm _ _
  refine ⟨u i / x i, ?_, fun j l => congrArg (fun a => a * x l) (eq j)⟩
  intro h
  apply hu
  ext j
  rw [eq j, h, zero_mul, Pi.zero_apply]

end Rows

section Switches

open Finset
variable {K : Type*} [Field K] {ι W : Type*} [DecidableEq ι]
variable [AddCommGroup W] [Module K W]

omit [DecidableEq ι] in
def shift (read : ι → W →ₗ[K] K) (v : ι → W) (s : Finset ι) (x : W) : W :=
  ∑ i ∈ s, (read i x) • v i

variable (read : ι → W →ₗ[K] K) (u v : ι → W) (s : Finset ι)
variable (zero : ∀ i j, read i (v j) = 0)

omit [DecidableEq ι] in
theorem shift_add (x y : W) :
    shift read v s (x+y) = shift read v s x + shift read v s y := by
  simp [shift, add_smul, Finset.sum_add_distrib]

omit [DecidableEq ι] in
theorem shift_sub (x y : W) :
    shift read v s (x-y) = shift read v s x - shift read v s y := by
  simp [shift, sub_smul, Finset.sum_sub_distrib]

include zero in
omit [DecidableEq ι] in
theorem shift_square (x : W) : shift read v s (shift read v s x) = 0 := by
  simp [shift,zero]

omit [DecidableEq ι] in
def shear (zero : ∀ i j, read i (v j) = 0) : W ≃ₗ[K] W where
  toFun x := x - shift read v s x
  invFun x := x + shift read v s x
  left_inv x := by
    simp [shift_sub,shift_square read v s zero]
  right_inv x := by
    simp [shift_add,shift_square read v s zero]
  map_add' x y := by
    rw [shift_add]
    abel
  map_smul' a x := by
    simp [shift,smul_sub,Finset.smul_sum,smul_smul]

/-- Each selected index exchanges exactly its two basis positions.
Different indices are disjoint. -/
def swap (s : Finset ι) : (ι × Bool) ≃ (ι × Bool) where
  toFun j := (j.1, if j.1 ∈ s then !j.2 else j.2)
  invFun j := (j.1, if j.1 ∈ s then !j.2 else j.2)
  left_inv := by
    rintro ⟨i,b⟩
    by_cases h : i ∈ s <;> simp [h]
  right_inv := by
    rintro ⟨i,b⟩
    by_cases h : i ∈ s <;> simp [h]

include zero in
theorem paired_columns (readout : ∀ i j, read i (u j) = if i = j then 1 else 0)
    (j : ι × Bool) :
    (if j.2 then shear read v s zero (u j.1 + v j.1)
     else u j.1 + if j.1 ∈ s then v j.1 else 0) =
    (if (swap s j).2 then u (swap s j).1 + v (swap s j).1 else u (swap s j).1) := by
  have h (i : ι) : shift read v s (u i + v i) = if i ∈ s then v i else 0 := by
    simp [shift,readout,zero,ite_smul]
  obtain ⟨i,b⟩ := j
  cases b <;> by_cases hi : i ∈ s <;> simp [shear,h,swap,hi]

end Switches

section Points

variable {K : Type*} [Field K] {ι V : Type*} [AddCommGroup V] [Module K V]

/-- In the lower-interval calculation, all points used by any form
of a submodule lie in its second summand. Small-set independence
therefore bounds even the union of those supports. -/
theorem bounded_support (x : ι → V) (U : Submodule K V) [Module.Finite K U]
    (S : Finset ι) (inside : ∀ i ∈ S, x i ∈ U)
    {k : ℕ} (small : Module.finrank K U ≤ k)
    (independent : ∀ T : Finset ι, T.card ≤ k+1 →
      LinearIndependent K (fun i : ↥T => x i.val)) :
    S.card ≤ Module.finrank K U := by
  by_contra large
  obtain ⟨T,sub,sz⟩ := Finset.exists_subset_card_eq
    (show Module.finrank K U + 1 ≤ S.card by omega)
  let y (i : ↥T) : U := ⟨x i.val,inside _ (sub i.property)⟩
  have h : LinearIndependent K y :=
    LinearIndependent.of_comp U.subtype (independent T (by omega))
  have bound := h.fintype_card_le_finrank
  rw [Fintype.card_coe,sz] at bound
  omega

end Points
end Places16
