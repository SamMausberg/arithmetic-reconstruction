import Arithmetic.Bases.LabelledGirth.RotaGirthPowerEnd
import Arithmetic.Bases.LabelledGirth.RotaGirthSeeds
import Arithmetic.Bases.LabelledGirth.RotaGirthPlanted

/-!
# Deterministic power bound for the high-girth problem

Choose the planting parameter `a = 4`. A quarter of all labels then remain
available per column. The reserve `p = ⌊n² / (4d)⌋` beats the obstruction
`p² ≤ 63 d n²` when `n² ≥ 1024 d³` and `n ≥ 100000 d`.
-/
noncomputable section
namespace Rota.Girth

variable {n d : ℕ}

lemma Power.reserve (hd : 0 < d) (hbig : 100000*d ≤ n) (hpow : 1024*d^3 ≤ n^2) :
    ∃ p : ℕ, 4*d*p ≤ n^2 ∧ 63*d*n^2 < p^2 := by
  have hn : 0 < n := by omega
  let p := n^2 / (4*d)
  have hp : 400 ≤ p := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 4*d)).mpr
    exact (show 400*(4*d) ≤ n by omega).trans (by nlinarith)
  have hr : n^2 < p*(4*d)+4*d := Nat.lt_div_mul_add (by positivity)
  have hu : 100*n^2 ≤ 401*d*p := by
    nlinarith only [hr, Nat.mul_le_mul_left d hp]
  have h : (401*d)^2 * (63*d*n^2) < (100*n^2)^2 := by
    calc
      _ = 10130463*d^3*n^2 := by ring
      _ < 10240000*d^3*n^2 := by
        exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
          (by decide) (by positivity)) (by positivity)
      _ = 10000*(1024*d^3)*n^2 := by ring
      _ ≤ 10000*n^2*n^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
      _ = _ := by ring
  refine ⟨p, Nat.mul_div_le _ _, ?_⟩
  have hb := h.trans_le (Nat.pow_le_pow_left hu 2)
  rw [mul_pow (401*d)] at hb
  exact lt_of_mul_lt_mul_left hb (Nat.zero_le _)

theorem power_of_local {α ι : Type*} [Fintype α] [Fintype ι]
    {M : Matroid α} {c : α → ι} (hlocal : PowerLocal α ι)
    (hd : 0 < d) (hbig : 100000*d ≤ n) (hpow : 1024*d^3 ≤ n^2)
    (hι : Fintype.card ι = n) (hα : Fintype.card α = n^2)
    (hM : M.E = Set.univ) (hr : rk M Set.univ = n) (hg : HighGirth M n d)
    (hc : ∀ i, M.IsBase {x | c x = i}) : Solved M c := by
  obtain ⟨p,hp,hpow'⟩ := Power.reserve hd hbig hpow
  obtain ⟨S⟩ := seed_of_size hd (by decide : 0 < 4) (by omega) hp hι hα hM hr hc
  obtain ⟨D⟩ := plant hι hM hr hc S
  refine power_of_plant hlocal hd hbig hι hα hM hr hg D ?_ hpow'
  intro j
  have hu := D.size j
  have he : 4 * (n + 49*d*n) ≤ n^2 := by
    rw [sq, show 4 * (n + 49*d*n) = (4+196*d)*n by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

end Rota.Girth
