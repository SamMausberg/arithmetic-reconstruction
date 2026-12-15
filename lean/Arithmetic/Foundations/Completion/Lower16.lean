import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The real factor-model obstruction

Groups have within-group covariance 2g-3 and between-group covariance -2.
A group all of whose squared norms exceed 2g-3 forces independence after
adjoining a single constant coordinate.
-/

namespace Lower16
open Module Finset
open scoped RealInnerProductSpace Classical
noncomputable section

variable {G L E : Type*} [Fintype G] [Fintype L]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def withinCov (G : Type*) [Fintype G] : ℝ := 2*(Fintype.card G : ℝ)-3

def variance (G L : Type*) [Fintype G] [Fintype L] : ℝ :=
  withinCov G + (Fintype.card L : ℝ)*(2*(Fintype.card G : ℝ)-1) + 1

/-- One label per group cannot have all its squared norms at most b. -/
theorem one_large [Nonempty G] (x : G → E)
    (across : ∀ i j, i ≠ j → ⟪x i,x j⟫ = -2) :
    ∃ i, withinCov G < ⟪x i,x i⟫ := by
  by_contra! small
  have neg (i : G) : ⟪x i,∑ j, x j⟫ < 0 := by
    have eq (j : G) :
        ⟪x i,x j⟫ = (if j = i then ⟪x i,x i⟫ + 2 else 0) - 2 := by
      by_cases h : j = i
      · simp [h]
      · simp [h,across i j (Ne.symm h)]
    rw [inner_sum]
    rw [Finset.sum_congr rfl (fun j _ => eq j)]
    simp only [sum_sub_distrib, sum_ite_eq', mem_univ, if_true, sum_const,
      card_univ, nsmul_eq_mul]
    unfold withinCov at small
    linarith [small i]
  have h : 0 ≤ ⟪∑ i, x i, ∑ i, x i⟫ := real_inner_self_nonneg
  rw [sum_inner] at h
  exact (not_lt_of_ge h) (sum_neg (fun i _ => neg i) univ_nonempty)

omit [Fintype L] in
theorem large_group [Nonempty G] (x : G → L → E)
    (across : ∀ i j a b, i ≠ j → ⟪x i a,x j b⟫ = -2) :
    ∃ i, ∀ a, withinCov G < ⟪x i a,x i a⟫ := by
  by_contra! small
  choose f hf using small
  obtain ⟨i,h⟩ := one_large (fun j => x j (f j)) (fun i j => across i j _ _)
  exact (not_lt_of_ge (hf i)) h

/-- Evaluate a relation of total coefficient zero against one vector,
then subtract a common off-diagonal value. -/
theorem vanish {I : Type*} [Fintype I] (v : I → E) (a : I → ℝ)
    (h : ∑ i, a i • v i = 0) (total : ∑ i, a i = 0) (i : I) (b : ℝ)
    (diag : b < ⟪v i,v i⟫)
    (off : ∀ j, j ≠ i → a j = 0 ∨ ⟪v j,v i⟫ = b) :
    a i = 0 := by
  have hs : ∑ j, a j * ⟪v j,v i⟫ = 0 := by
    simp_rw [← real_inner_smul_left]
    rw [← sum_inner,h,inner_zero_left]
  have eq : ∑ j, a j * (⟪v j,v i⟫ - b) = 0 := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, hs, ← sum_mul, total, zero_mul, sub_self]
  rw [sum_eq_single i] at eq
  · exact (mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr diag.ne')
  · intro j _ hj
    rcases off j hj with ha | hp
    · rw [ha,zero_mul]
    · rw [hp,sub_self,mul_zero]
  · simp

omit [Fintype G] [Fintype L] in
def select (x : G → L → E) (p : G) (a : L) : {i : G // i ≠ p} ⊕ L → E
  | Sum.inl i => x i.val a
  | Sum.inr j => x p j

/-- Take one row from each other group and the whole exceptional group. -/
theorem independent (x : G → L → E) (p : G) (a : L)
    (within : ∀ i b c, b ≠ c → ⟪x i b,x i c⟫ = withinCov G)
    (across : ∀ i j b c, i ≠ j → ⟪x i b,x j c⟫ = -2)
    (big : ∀ b, withinCov G < ⟪x p b,x p b⟫) :
    LinearIndependent ℝ (fun i => (select x p a i,(1 : ℝ))) := by
  let v := select x p a
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have vector : ∑ i, c i • v i = 0 := by
    simpa only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero] using congrArg Prod.fst hc
  have total : ∑ i, c i = 0 := by
    simpa only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero, smul_eq_mul, mul_one] using congrArg Prod.snd hc
  have first (i : {i : G // i ≠ p}) : c (Sum.inl i) = 0 := by
    apply vanish v c vector total (Sum.inl i) (-2)
    · have h : 0 ≤ ⟪v (Sum.inl i), v (Sum.inl i)⟫ := real_inner_self_nonneg
      linarith
    · intro j h
      right
      cases j with
      | inl j =>
        exact across j.val i.val a a (fun e => h (congrArg Sum.inl (Subtype.ext e)))
      | inr j => exact across p i.val j a i.property.symm
  intro i
  cases i with
  | inl i => exact first i
  | inr i =>
    apply vanish v c vector total (Sum.inr i) (withinCov G) (big i)
    intro j h
    cases j with
    | inl j => exact Or.inl (first j)
    | inr j => exact Or.inr (within p j i (fun e => h (congrArg Sum.inr e)))

/-- Every Gram realization needs at least g+l-2 dimensions, even with
no upper bounds at all on the vector lengths. -/
theorem lower [Nonempty G] [Nonempty L] [FiniteDimensional ℝ E]
    (x : G → L → E)
    (within : ∀ i b c, b ≠ c → ⟪x i b,x i c⟫ = withinCov G)
    (across : ∀ i j b c, i ≠ j → ⟪x i b,x j c⟫ = -2) :
    Fintype.card G + Fintype.card L ≤ finrank ℝ E + 2 := by
  obtain ⟨p,hp⟩ := large_group x across
  obtain ⟨a⟩ := ‹Nonempty L›
  have h := (independent x p a within across hp).fintype_card_le_finrank
  rw [Fintype.card_sum, finrank_prod, Module.finrank_self] at h
  have count : Fintype.card {i : G // i ≠ p} = Fintype.card G - 1 := by
    have e := Fintype.card_subtype_compl (fun i => i = p)
    rw [Fintype.card_subtype_eq] at e
    exact e
  omega


/-- Coordinate formulation for comparison with the explicit construction. -/
theorem coordinate_lower [Nonempty G] [Nonempty L] [DecidableEq G]
    {m : ℕ} (x : G × L → Fin m → ℝ)
    (h : ∀ p q, p ≠ q → x p ⬝ᵥ x q = (if p.1 = q.1 then 2*(Fintype.card G : ℝ)-3 else -2)) :
    Fintype.card G + Fintype.card L ≤ m+2 := by
  let u (i : G) (j : L) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (x (i,j))
  have form (i j : G) (a b : L) :
      ⟪u i a,u j b⟫ = x (i,a) ⬝ᵥ x (j,b) := by
    rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct]
    simp [u]
  have e : finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := by simp
  conv_rhs => lhs; rw [← e]
  apply lower u
  · intro i a b ne
    rw [form,h _ _ (by simp [ne]),if_pos rfl,withinCov]
  · intro i j a b ne
    rw [form,h _ _ (by simp [ne]),if_neg ne]

end
end Lower16
