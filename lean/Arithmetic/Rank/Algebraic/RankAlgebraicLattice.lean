import Arithmetic.Rank.Algebraic.RankAlgebraicApproximate

/-!
A positive real vector in the span of a rational family is approximated,
after a common scaling, by strictly positive integral combinations with
signed integral coefficients. The statement records the actual coefficients.
-/
namespace RankAlgebraic
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem denominators (x : ι → ℚ) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ i, ∃ z : ℤ, (z:ℚ) = (Q:ℚ) * x i := by
  refine ⟨∏ i, (x i).den,Finset.prod_pos (fun i _ => Rat.den_pos _),fun i => ?_⟩
  obtain ⟨d,hd⟩ := Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
  refine ⟨(x i).num * d,?_⟩
  rw [hd,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,mul_right_comm,Rat.den_mul_eq_num]

theorem approximate_family (A : κ → ι → ℚ) (x : ι → ℝ) (y : κ → ℝ)
    (hy : ∀ j, ∑ i, x i * (A j i:ℝ) = y j) (hp : ∀ j, 0 < y j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (u : ι → ℤ) (w : κ → ℕ), ∀ j,
      0 < w j ∧ (w j:ℚ) = ∑ i, (u i:ℚ) * A j i ∧ |(w j:ℝ)-m*y j| ≤ ε := by
  obtain ⟨Q,hQ,hz⟩ := denominators (fun p : κ × ι => A p.1 p.2)
  choose z hz using hz
  let L := ∑ j, ∑ i, |(A j i:ℝ)|
  have hL : 0 ≤ L := Finset.sum_nonneg (fun j _ =>
    Finset.sum_nonneg (fun i _ => abs_nonneg _))
  have hL' : 0 < L+1 := by linarith
  let δ := ε/(L+1)
  have hδ : 0 < δ := div_pos hε hL'
  obtain ⟨m,hm,v,hv⟩ := approximate_multiple x hδ hQ (∑ j, ε/y j)
  let u (i : ι) : ℤ := Q*v i
  let w (j : κ) : ℤ := ∑ i, v i*z (j,i)
  have hw (j : κ) : (w j:ℚ) = ∑ i, (u i:ℚ)*A j i := by
    unfold w
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [u,Int.cast_mul,Int.cast_natCast,hz]
    ring
  have hw' (j : κ) : (w j:ℝ) = ∑ i, (Q*v i:ℝ)*(A j i:ℝ) := by
    have h := congrArg (fun q : ℚ => (q:ℝ)) (hw j)
    simpa [u] using h
  have he (j : κ) : |(w j:ℝ)-m*y j| ≤ ε := by
    rw [hw',←hy j,Finset.mul_sum,←Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |(Q*v i:ℝ)*(A j i:ℝ) - m*(x i*(A j i:ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, δ * |(A j i:ℝ)| := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [←mul_assoc,←sub_mul,abs_mul]
        exact mul_le_mul_of_nonneg_right (hv i).le (abs_nonneg _)
      _ ≤ δ*(L+1) := by
        rw [←Finset.mul_sum]
        have h : (∑ i, |(A j i:ℝ)|) ≤ L :=
          Finset.single_le_sum (f := fun j => ∑ i, |(A j i:ℝ)|)
            (fun j _ => Finset.sum_nonneg (fun i _ => abs_nonneg _)) (Finset.mem_univ j)
        exact mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = ε := div_mul_cancel₀ _ hL'.ne'
  have hwpos (j : κ) : 0 < w j := by
    have hc : ε/y j ≤ ∑ j, ε/y j :=
      Finset.single_le_sum (f := fun j => ε/y j)
        (fun k _ => (div_pos hε (hp k)).le) (Finset.mem_univ j)
    have h₁ := (div_lt_iff₀ (hp j)).mp (hc.trans_lt hm)
    have h₂ := (abs_le.mp (he j)).1
    exact_mod_cast (show 0 < (w j:ℝ) by linarith)
  refine ⟨m,u,fun j => (w j).toNat,fun j => ?_⟩
  have hh := hwpos j
  refine ⟨show 0 < (w j).toNat by omega,?_,?_⟩
  · rw [←Int.cast_natCast,Int.toNat_of_nonneg hh.le]
    exact hw j
  · rw [←Int.cast_natCast,Int.toNat_of_nonneg hh.le]
    exact he j

end
end RankAlgebraic
