import Arithmetic.Rank.Profiles.NCBlocks
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith

/-!
Rank inequalities for approximate block factorizations, and for sums
of pairwise orthogonal idempotents up to bounded rank errors.
-/
namespace RankAlgebraic
open RankGap.Transfer Module LinearMap NCPoly
noncomputable section
open scoped Classical

variable {ι K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {d : ℕ}

theorem near_sum (H : Finset ι) {f g : ι → End K W} (h : ∀ i, Near (f i) (g i) d) :
    Near (∑ i ∈ H, f i) (∑ i ∈ H, g i) (H.card*d) := by
  unfold Near
  rw [←Finset.sum_sub_distrib]
  refine (rk_sum _ _).trans ?_
  exact (Finset.sum_le_sum (fun i _ => (h i).bound)).trans_eq (by simp)

theorem near_power {A B F : End K W} (h : Near (A*F) (F*B) d) (l : ℕ) :
    Near (A^l*F) (F*B^l) (l*d) := by
  induction l with
  | zero => simpa using Near.refl F
  | succ l ih =>
    rw [pow_succ,pow_succ, Nat.succ_mul]
    rw [mul_assoc,← mul_assoc F]
    have h₁ := h.left (A^l)
    rw [←mul_assoc _ F B] at h₁
    rw [Nat.add_comm]
    exact h₁.trans (ih.right B)

variable [Fintype ι]

theorem factor_lower (L R E : ι → End K W) (D : End K W)
    (h : ∀ i j, Near (L i * D * R j) (if i = j then E i else 0) d) :
    ∑ i, rk (E i) ≤ rk D + Fintype.card ι * (Fintype.card ι * d) := by
  let A : W →ₗ[K] (ι → W) := LinearMap.pi L
  let B : (ι → W) →ₗ[K] W := ∑ j, (R j).comp (LinearMap.proj j)
  let M := A.comp (D.comp B)
  have hm (i j : ι) : block M i j = L i * D * R j := by
    apply LinearMap.ext
    intro v
    simp [M,A,B,block,apply_ite,Pi.single_apply,End.mul_apply]
  have he (i j : ι) : block (diagonalOp E) i j = if i = j then E i else 0 := by
    apply LinearMap.ext
    intro v
    by_cases h : i = j <;> simp [block,h]
  have hh (i j : ι) : rk (block (diagonalOp E - M) i j) ≤ d := by
    rw [block_sub,he,hm]
    exact (h i j).symm.bound
  have hu : rk (diagonalOp E - M) ≤ Fintype.card ι * (Fintype.card ι * d) := by
    apply (block_rank_le _).trans
    apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hh i j))).trans
    simp
  rw [←diagonal_rank]
  exact (rk_le _ M).trans (Nat.add_le_add
    ((rk_comp_right A _).trans (rk_comp_left D _)) hu)

variable (E : ι → End K W)
    (hp : ∀ i j, Near (E i * E j) (if i = j then E i else 0) d)
include hp

theorem total_bound (ht : Near (∑ i, E i) 1 d) :
    |(∑ i, (rk (E i):ℝ)) - finrank K W| ≤ ((Fintype.card ι * (Fintype.card ι*d) + d:ℕ):ℝ) := by
  have h₁ := factor_lower E E E 1 (d := d) (by simpa using hp)
  rw [rk_one] at h₁
  have h₂ := ht.symm.rank.trans (Nat.add_le_add_right (rk_sum _ _) d)
  rw [rk_one] at h₂
  rw [←Nat.cast_sum,abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    exact_mod_cast (show finrank K W ≤ _ by omega)
  · rw [sub_le_iff_le_add]
    exact_mod_cast (show ∑ i, rk (E i) ≤ _ by omega)

theorem partial_bound (H : Finset ι) :
    |(rk (∑ i ∈ H, E i):ℝ) - ∑ i ∈ H, (rk (E i):ℝ)| ≤
      ((Fintype.card ι * (Fintype.card ι * ((Fintype.card ι+1)*d)):ℕ):ℝ) := by
  let P := ∑ i ∈ H, E i
  let Q (i : ι) := if i ∈ H then E i else 0
  have hq (j : ι) : Near (P*E j) (Q j) (Fintype.card ι*d) := by
    have h := near_sum H (f := fun i => E i * E j)
      (g := fun i => if i = j then E i else 0) (fun i => hp i j)
    have hh := h.mono (Nat.mul_le_mul_right d (Finset.card_le_univ H))
    simpa [P,Q,Finset.sum_mul] using hh
  have hq' (i j : ι) :
      Near (E i * P * E j) (if i = j then Q i else 0) ((Fintype.card ι+1)*d) := by
    rw [mul_assoc,Nat.succ_mul]
    apply ((hq j).left _).trans
    by_cases hj : j ∈ H
    · by_cases hij : i = j
      · subst i
        simpa [Q,hj] using hp j j
      · simpa [Q,hj,hij] using hp i j
    · have he : (if i = j then Q i else 0) = 0 := by split <;> simp_all [Q]
      simp [Q,hj,he,Near]
  have hl := factor_lower E E Q P hq'
  have hsum : ∑ i, rk (Q i) = ∑ i ∈ H, rk (E i) := by
    simp [Q,apply_ite rk]
  rw [hsum] at hl
  rw [←Nat.cast_sum,abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr (rk_sum _ _))),
    neg_sub,sub_le_iff_le_add]
  exact_mod_cast (show ∑ i ∈ H, rk (E i) ≤ _ by unfold P at hl; omega)

end
end RankAlgebraic
