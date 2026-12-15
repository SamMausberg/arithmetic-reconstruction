import Arithmetic.Rank.Algebraic.RankAlgebraicTrace
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Order.Floor.Ring

/-!
Simultaneous approximation by multiples of a prescribed denominator.
The common scale can be required to exceed any specified bound.
-/
namespace RankAlgebraic
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem approximate (x : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∃ z : ι → ℤ, ∀ i, |(z i:ℝ)-m*x i| < ε := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  have hn : 0 < (N:ℝ) := lt_trans (by positivity) hN
  have hε' := (div_lt_iff₀ hε).mp hN
  let y (t : ℕ) (i : ι) := (N:ℝ)*Int.fract (t*x i)
  have hy (t : ℕ) (i : ι) : 0 ≤ y t i :=
    mul_nonneg hn.le (Int.fract_nonneg _)
  have hy' (t : ℕ) (i : ι) : y t i < N :=
    mul_lt_of_lt_one_right hn (Int.fract_lt_one _)
  let color (t : ℕ) (i : ι) : Fin N := ⟨⌊y t i⌋₊,(Nat.floor_lt (hy t i)).mpr (hy' t i)⟩
  obtain ⟨p,q,hpq,hc⟩ : ∃ p q, p < q ∧ color p = color q := by
    obtain ⟨p,q,h,hc⟩ := Finite.exists_ne_map_eq_of_infinite color
    rcases lt_or_gt_of_ne h with h|h
    · exact ⟨p,q,h,hc⟩
    · exact ⟨q,p,h,hc.symm⟩
  refine ⟨q-p,Nat.sub_pos_of_lt hpq,fun i => ⌊q*x i⌋-⌊p*x i⌋,fun i => ?_⟩
  have he : ⌊y p i⌋₊ = ⌊y q i⌋₊ := congrArg Fin.val (congrFun hc i)
  have hlo := Nat.floor_le (hy p i)
  have hhi := Nat.lt_floor_add_one (y p i)
  rw [he] at hlo hhi
  have hi : |y p i-y q i| < 1 := by
    rw [abs_lt]
    constructor <;> linarith only [hlo,hhi,Nat.floor_le (hy q i),Nat.lt_floor_add_one (y q i)]
  rw [Int.cast_sub,Nat.cast_sub hpq.le]
  apply lt_of_mul_lt_mul_left _ hn.le
  rw [←abs_of_pos hn,←abs_mul,abs_of_pos hn]
  refine lt_trans (lt_of_eq_of_lt ?_ hi) hε'
  apply congrArg abs
  simp only [y,Int.fract]
  ring

theorem approximate_multiple (x : ι → ℝ) {ε : ℝ} (hε : 0 < ε)
    {Q : ℕ} (hQ : 0 < Q) (C : ℝ) :
    ∃ m : ℕ, C < (m:ℝ) ∧ ∃ z : ι → ℤ, ∀ i, |(Q:ℝ)*z i-m*x i| < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt C
  have hQ' : 0 < (Q:ℝ) := by exact_mod_cast hQ
  obtain ⟨k,hk,z,hz⟩ := approximate (fun i => (n:ℝ)*x i/Q) (div_pos hε hQ')
  have hnk : n ≤ n*k := by simpa using Nat.mul_le_mul_left n hk
  refine ⟨n*k,hn.trans_le (Nat.cast_le.mpr hnk),z,fun i => ?_⟩
  have h := (lt_div_iff₀ hQ').mp (hz i)
  rw [←abs_of_pos hQ',←abs_mul,abs_of_pos hQ'] at h
  refine lt_of_eq_of_lt ?_ h
  apply congrArg abs
  push_cast
  field_simp

end
end RankAlgebraic
