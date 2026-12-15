import Arithmetic.Rank.Decidability.RankStrictUpper
import Arithmetic.Rank.Profiles.GraphProfiles

/-!
Realizing the positive part of a signed rational comparison. The
single unit in the residual profile changes strict attainment but
disappears in the infimum by subadditivity under block-size dilation.
-/
namespace RankUniversal.Graphs.Strict
open RankGap.Graph922 RankGap.Profiles Postfix
noncomputable section

variable (K : Type*) [Field K] (x : Input)

def gap := (x.2.2:ℝ)*fractionalHaemers K (graph x.1) - x.2.1

def defect := max 0 (gap K x)

theorem near_ratio (s : GraphInput) (b : ℕ) {t : ℝ}
    (h : (b:ℝ)*fractionalHaemers K (graph s) < t) :
    ∃ n : ℕ, 0 < n ∧ (b:ℝ)*least K (graph s) n < t*n := by
  rcases Nat.eq_zero_or_pos b with hb|hb
  · exact ⟨1,Nat.one_pos,by simpa [hb] using h⟩
  have hp : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  obtain ⟨_,⟨n,hn,r,hr,rfl⟩,_,hl⟩ :=
    (glb K s).exists_between ((lt_div_iff₀' hp).mpr h)
  have he := (lt_div_iff₀' hp).mp hl
  rw [←mul_div_assoc,div_lt_iff₀ (Nat.cast_pos.mpr hn)] at he
  exact ⟨n,hn,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((minimum K _ _).2 hr))
    hp.le).trans_lt he⟩

theorem defect_lower : defect K x ∈ lowerBounds (NCPoly.costs K (matrix (equations x))) := by
  rintro _ ⟨n,hn,X,rfl⟩
  let r := least K (graph x.1) n
  let c := NCPoly.rank (matrix (equations x)) X
  have hr : IsLeast (rankSet K (graph x.1) n) r := minimum K _ _
  have hv := value_le hn hr.1
  have hc : 1+x.2.2*r-x.2.1*n ≤ c := (equation_profile K x hn hr).2 ⟨X,rfl⟩
  have hcn : (x.2.2:ℝ)*r ≤ (c:ℝ)+x.2.1*n := by
    exact_mod_cast (show x.2.2*r ≤ c+x.2.1*n by omega)
  have hm := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg x.2.2)
  rw [←mul_div_assoc] at hm
  have hd : (x.2.2:ℝ)*r/n ≤ (c:ℝ)/n + x.2.1 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn),add_mul,div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
    exact hcn
  exact max_le (by positivity) (sub_le_iff_le_add.mpr (hm.trans hd))

theorem defect_upper {t : ℝ} (ht : defect K x < t) :
    ∃ y ∈ NCPoly.costs K (matrix (equations x)), y < t := by
  obtain ⟨ht₀,ht₁⟩ := max_lt_iff.mp ht
  obtain ⟨n,hn,hs⟩ := near_ratio K x.1 x.2.2 (sub_lt_iff_lt_add.mp ht₁)
  let r := least K (graph x.1) n
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hs)
  let m := k+1
  let N := n*m
  have hN : 0 < N := Nat.mul_pos hn (Nat.succ_pos k)
  let R := least K (graph x.1) N
  have hr : R ≤ r*m := (subadd K (graph x.1)).multiple n m
  have hka : 1 < ((t+x.2.1)*n-(x.2.2:ℝ)*r)*(m:ℝ) := by
    rw [show (m:ℝ) = k+1 by simp [m]]
    exact (div_lt_iff₀ (by positivity)).mp hk
  have hle : (x.2.2:ℝ)*R ≤ (x.2.2:ℝ)*(r*m:ℕ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) (by positivity)
  have hstrict : (1:ℝ)+x.2.2*R < (t+x.2.1)*N := by
    rw [Nat.cast_mul] at hle
    rw [show (N:ℝ) = (n:ℝ)*m by simp [N]]
    linarith only [hka,hle]
  have hmin := equation_profile K x hN (minimum K (graph x.1) N)
  obtain ⟨X,hX⟩ := hmin.1
  refine ⟨_,⟨N,hN,X,rfl⟩,?_⟩
  rw [div_lt_iff₀ (Nat.cast_pos.mpr hN),←hX]
  change ((1+x.2.2*R-x.2.1*N:ℕ):ℝ) < t*N
  rcases Nat.le_total (1+x.2.2*R) (x.2.1*N) with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    positivity
  · rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_mul]
    linarith only [hstrict]

theorem defect_glb : IsGLB (NCPoly.costs K (matrix (equations x))) (defect K x) := by
  refine ⟨defect_lower K x,?_⟩
  intro t ht
  by_contra! hn
  obtain ⟨y,hy,hl⟩ := defect_upper K x hn
  exact hl.not_ge (ht hy)

end
end RankUniversal.Graphs.Strict
