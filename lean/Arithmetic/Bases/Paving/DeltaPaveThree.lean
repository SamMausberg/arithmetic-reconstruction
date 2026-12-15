import Arithmetic.Bases.Paving.DeltaPaveRatios

/-! When the rank is at least six, three movable rows suffice. -/
noncomputable section
open scoped Classical
open Set Function
namespace Rota.Delta.Pave

variable {α ι : Type*} [Fintype α] [Fintype ι] {n : ℕ}
    {B : ι → Set α} {R : Rank α} {A A' A₀ : ι → Fin n → α}
    {I D : Set ι} {L J Q : Set (Fin n)} {a b c j l : Fin n} {S : Set α}
    {s k : ℕ}

namespace Play
variable (G : Play R B A₀)
include G

lemma three (hn : 6 ≤ n) (hi : 3 ≤ I.ncard) :
    ∃ A ∈ arena B I A₀, Ready R A := by
  let m := n-2
  have hm : 4 ≤ m := by unfold m; omega
  have he : n = m+2 := by unfold m; omega
  let Ω := arena B I A₀
  let E := level R Ω
  have hm' (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ m-2) : 3^k * (E k).ncard ≤ Ω.ncard := by
    refine ratio_reduce (pow_pos (Nat.factorial_pos _) 3)
      (G.base_bound (by omega) hi (by omega : 3 ≤ n-(k+1))) ?_
    have hc : (n-2).choose (n-(k+1)) = m.choose (k-1) :=
      Nat.choose_symm_of_eq_add (by omega)
    rw [hc,show n-(k+2) = m-k by omega,he]
    exact Ratios.middle hm hk hu
  have hh : 4 * (E (m-1)).ncard ≤ Ω.ncard := by
    refine ratio_reduce (pow_pos (Nat.factorial_pos _) 2)
      (G.base_bound (by omega) (by omega : 2 ≤ I.ncard) (by omega : 2 ≤ n-(m-1+1))) ?_
    have hc : n.choose (m-1+2) = m+2 := by
      rw [show n.choose (m-1+2) = n.choose 1 from Nat.choose_symm_of_eq_add (by omega),
        Nat.choose_one_right,he]
    rw [hc,show n-(m-1+1) = 2 by omega,show n-(m-1+2) = 1 by omega,
      Nat.factorial_one,one_pow,mul_one]
    exact Ratios.second_last hm
  have hl : 4 * (E m).ncard ≤ Ω.ncard := by
    refine ratio_reduce (pow_pos (Nat.factorial_pos _) 1)
      (G.base_bound (by omega) (by omega : 1 ≤ I.ncard) (by omega : 1 ≤ n-(m+1))) ?_
    rw [← he,Nat.choose_self,one_mul,Nat.sub_self,Nat.factorial_zero,
      pow_one,mul_one,pow_one,show n-(m+1) = 1 by omega,Nat.choose_one_right]
    exact (Ratios.last hm).le
  obtain ⟨A,hA,h⟩ := bands Ω E (G.pos _) hm' hh hl
  refine ⟨A,hA,?_⟩
  by_contra hb
  obtain ⟨k,hk,hu,hc⟩ := G.level_of_bad (by omega) hA hb
  exact h k hk hu hc

end Play
end Rota.Delta.Pave
