import Arithmetic.Bases.RepeatedPoints.RotaFullFinishDef
import Arithmetic.Bases.RepeatedPoints.RotaFullCounts
/-! Size conditions for the final rectangular arguments. -/

-- The parameters in the size estimates use powers up to 600.
set_option exponentiation.threshold 640
noncomputable section
open scoped Classical
namespace Rota.Full
open Set Girth

variable {β ι : Type*} [Fintype β] [Fintype ι]
  {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}
  {X : Config M B n d L h k m} {Y : Template X}
  {Z : Action β ι L h} {T : Block L h → ι → Set β}

namespace Config
variable (X : Config M B n d L h k m)

lemma size_floor (s : Block L h) : n ≤ 2*k*X.size s :=
  X.par.floor.trans (Nat.mul_le_mul_left _ (X.groups.width s).1)

lemma size_pos (s : Block L h) : 0 < X.size s :=
  Nat.pos_of_mul_pos_left (X.par.npos.trans_le (X.size_floor s))

lemma size_le_n (s : Block L h) : X.size s ≤ n := by
  refine le_trans ?_ X.groups.total.le
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)

include X in
lemma power_large : 10^8 ≤ L^20 :=
  le_trans (by have := X.par.lo; omega : 10^8 ≤ L) (Nat.le_self_pow (by decide) _)

lemma power_big (s : Block L h) : (L^20)^20*n ≤ (X.size s)^2 := by
  have h₁ : (L^20)^20 ≤ k^2 := by
    refine le_trans ?_ (Nat.pow_le_pow_left X.par.Lpow 2)
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right X.par.Lpos (by decide)
  have h₂ : 4*k^2*(L^20)^20 ≤ n := by
    refine le_trans (Nat.mul_le_mul_left _ h₁) ?_
    linarith only [X.par.cko (q:=4) (by decide),Nat.zero_le n]
  have h₃ := Nat.pow_le_pow_left (X.size_floor s) 2
  apply Nat.le_of_mul_le_mul_left _ X.par.npos
  linarith only [Nat.mul_le_mul_left ((L^20)^20) h₃,Nat.mul_le_mul_right (X.size s ^ 2) h₂]

lemma power_small (s : Block L h) (i : ι) : (L^20)^4*(X.fixed i).ncard ≤ X.size s := by
  have h₁ : 4*(L^20)^4 ≤ k := by
    rw [← pow_mul]
    exact le_trans (Nat.mul_le_mul_right _ (by decide : 4 ≤ 1000)) (X.par.clo (by decide))
  have h₂ : 4*k*(L^20)^4 ≤ k^20 := by
    refine le_trans ?_ (Nat.pow_le_pow_right X.par.kpos (by decide : 2 ≤ 20))
    linarith only [Nat.mul_le_mul_left k h₁]
  have h₃ := (Nat.mul_le_mul_right _ h₂).trans (X.fixed_small i)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*k by have := X.par.kpos; omega)
  linarith only [h₃,X.size_floor s]

lemma power_rare (s : Block L h) {z : ℕ} (hz : k^2*z ≤ n) :
    (L^20)^2*z ≤ X.size s := by
  have h₁ : 2*(L^20)^2 ≤ k := by
    rw [← pow_mul]
    exact le_trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 1000)) (X.par.clo (by decide))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*k by have := X.par.kpos; omega)
  linarith only [Nat.mul_le_mul_right (k*z) h₁,hz,X.size_floor s]

lemma active_big (r : Fin L) : 10^9*d ≤ (X.A r).ncard := by
  have hk : 2*10^9 ≤ k := by have := X.par.lo; have := X.par.Lk; omega
  have hm : k*d ≤ m := by
    rw [← X.par.active]
    apply (Nat.le_div_iff_mul_le (show 0 < k^5 by have := X.par.kpos; positivity)).mpr
    refine le_trans ?_ (le_trans (Nat.mul_le_mul_right d
      (Nat.pow_le_pow_right X.par.kpos (by decide : 6 ≤ 100))) X.par.large)
    exact le_of_eq (by ring)
  linarith only [Nat.mul_le_mul_right d hk,hm,X.flats.many r]

lemma active_small (s : Block L h) : 10^5*(X.A s.1.1).ncard ≤ X.size s := by
  have hc := (Set.ncard_le_ncard (X.flats.retained s.1.1)).trans_eq (X.groups.count _)
  have hk : 10^5 ≤ k^4 :=
    le_trans (by have := X.par.lo; have := X.par.Lk; omega : 10^5 ≤ k)
      (Nat.le_self_pow (by decide) _)
  refine le_trans (Nat.mul_le_mul hk hc) (le_trans ?_ (X.groups.width s).1)
  apply (Nat.le_div_iff_mul_le X.par.kpos).mpr
  have hh : k^5*m ≤ n := by rw [← X.par.active]; exact Nat.mul_div_le _ _
  linarith only [hh]

end Config
end Rota.Full
