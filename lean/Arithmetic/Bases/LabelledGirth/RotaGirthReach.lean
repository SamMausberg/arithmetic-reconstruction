import Arithmetic.Bases.LabelledGirth.RotaGirthReachGap
import Arithmetic.Bases.LabelledGirth.RotaGirthSeeds
import Arithmetic.Bases.LabelledGirth.RotaGirthPlanted

/-!
# Iterating the rank bound

Set `K = 2^(T+3)` and choose reserve `p = 4*K*n`. The gap inequality implies
that a column carrying `L` units of rank loss at time `t < T` forces more
than `K*L` marked rows in some column at time `t+1`. Starting with one
deficient column gives the contradiction at time `T`.
-/
noncomputable section
namespace Rota.Girth

variable {α ι : Type*} [Fintype α] [Fintype ι] {n d T : ℕ} {M : Matroid α} {c : α → ι}

private lemma grow {k w b : ℕ} (hn : 0 < n) (hw : b < k*w)
    (h : 4*k*n*w ≤ (k*w+2*b)*n) : False := by
  apply (Nat.mul_lt_mul_of_pos_right (show k*w+2*b < 4*(k*w) by omega) hn).not_ge
  convert h using 1
  ring

lemma ReachData.propagate {D : PlantedData n d 4 (4*2^(T+3)*n) M c}
    (R : ReachData n d T M c D.A D.P)
    (hd : 0 < d) (h₂ : 1000*2^(T+3)*(d+T+1) ≤ n)
    (hι : Fintype.card ι = n) (hM : M.E = Set.univ) (hr : rk M Set.univ = n)
    (hg : HighGirth M n d) (t : ℕ) (ht : t ≤ T) :
    ∃ j, (2^(T+3))^t ≤ R.load t j := by
  have hn : 0 < n := lt_of_lt_of_le (by positivity) h₂
  let k := 2^(T+3)
  induction t with
  | zero => exact ⟨R.root, by rw [pow_zero]; exact R.start_pos⟩
  | succ t ih =>
    obtain ⟨j,hj⟩ := ih (by omega)
    have hp : 0 < k^(t+1) := by unfold k; positivity
    by_contra! h
    have hB (l : ι) : (R.W (t+1) l).ncard ≤ k^(t+1)-1 := by
      have he : (R.W (t+1) l).ncard + R.bonus l < k^(t+1) := h l
      omega
    have hw : k^(t+1)-1 < k*R.load t j := by
      refine lt_of_lt_of_le (Nat.sub_lt hp (by decide : 0 < 1)) ?_
      rw [pow_succ', Nat.mul_le_mul_left_iff (by unfold k; positivity : 0 < k)]
      exact hj
    exact grow hn hw (R.gap hd h₂ hι hM hr hg ht j hB)

theorem reach (hlocal : ReachLocal α ι)
    (hd : 0 < d) (hT : 1 ≤ T) (hbig : 100000*d ≤ n)
    (h₁ : 1000*(T+1)*(d+T+1) ≤ n) (h₂ : 1000*2^(T+3)*(d+T+1) ≤ n)
    (h₃ : 10*d < (2^(T+3))^T) (hι : Fintype.card ι = n) (hα : Fintype.card α = n^2)
    (hM : M.E = Set.univ) (hr : rk M Set.univ = n) (hg : HighGirth M n d)
    (hc : ∀ i, M.IsBase {x | c x = i}) : Solved M c := by
  have hp : 4*d*(4*2^(T+3)*n) ≤ n^2 := by
    have hz : 16*2^(T+3)*d ≤ n := by
      apply le_trans _ h₂
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (by omega)
    rw [sq, show 4*d*(4*2^(T+3)*n) = 16*2^(T+3)*d*n by ring]
    exact Nat.mul_le_mul_right _ hz
  obtain ⟨S⟩ := seed_of_size hd (by decide : 0 < 4) (by omega) hp hι hα hM hr hc
  obtain ⟨D⟩ := plant hι hM hr hc S
  by_contra hno
  obtain ⟨R⟩ := hlocal n d T M c D.A D.P hd hT hbig h₁ h₂
    hι hα hM hr hg D.layout D.thin hno
  obtain ⟨j,hj⟩ := R.propagate hd h₂ hι hM hr hg T le_rfl
  exact h₃.not_ge (hj.trans (R.load_bound hd le_rfl j))

end Rota.Girth
