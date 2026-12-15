import Arithmetic.Rank.Orthogonal.SingleRow
import Mathlib.Analysis.Complex.Basic

/-!
Euclidean contractions on complex coordinate spaces. The same block
row has minimum rank one when the variables must be contractions.
Multiplying on the left by 2I-X separates the two minima.
-/

namespace RankGap.Orthogonal

open Module LinearMap Transfer Ternary.Shift
noncomputable section

variable {N : ℕ}
local notation "V" => Vec ℂ N

def energy (x : V) := ∑ i, Complex.normSq (x i)

/-- Euclidean operator norm at most one, stated without square roots. -/
def Short (f : End ℂ V) : Prop := ∀ x, energy (f x) ≤ energy x

theorem Short.one : Short (1 : End ℂ V) := fun _ => le_rfl

theorem Short.scramble (f : End ℂ V) (g : Fin N → Fin N) (hg : Function.Injective g)
    (hp : ∀ x i, Complex.normSq (f x i) ≤ Complex.normSq (x (g i))) : Short f := by
  intro x
  calc
    energy (f x) ≤ ∑ i, Complex.normSq (x (g i)) := Finset.sum_le_sum (fun i _ => hp x i)
    _ = energy x := Fintype.sum_bijective g ⟨hg,Finite.surjective_of_injective hg⟩ _ _ (fun _ => rfl)

theorem short_A : Short (A ℂ N) := by
  let g (i : Fin N) : Fin N := ⟨if i.val+1 < N then i.val+1 else 0,by split <;> omega⟩
  have hi : Function.Injective g := by
    intro i j hij
    have h := congrArg Fin.val hij
    simp only [g] at h
    split_ifs at h <;> apply Fin.ext <;> omega
  refine Short.scramble _ g hi (fun x i => ?_)
  rw [A_apply]
  split
  next h => simp [g,h]
  next => simpa using Complex.normSq_nonneg (x (g i))

theorem short_C : Short (C ℂ N) := by
  refine Short.scramble _ _root_.id Function.injective_id (fun x i => ?_)
  rw [C_apply]
  split
  · exact le_rfl
  · simpa using Complex.normSq_nonneg (x i)

theorem short_back : Short (back ℂ N) := by
  let g (i : Fin N) : Fin N := ⟨if i.val = 0 then N-1 else i.val-1,by split <;> omega⟩
  have hi : Function.Injective g := by
    intro i j hij
    have h := congrArg Fin.val hij
    simp only [g] at h
    split_ifs at h <;> apply Fin.ext <;> omega
  refine Short.scramble _ g hi (fun x i => ?_)
  rw [back_apply]
  by_cases h : i.val = 0
  · simpa only [h,if_true,map_zero] using Complex.normSq_nonneg (x (g i))
  · rw [if_neg h,B_apply]
    split <;> simp [g,h]

theorem energy_permute (x : V) : energy (permute ℂ N x) = energy x := by
  apply Fintype.sum_bijective (position N)
    ⟨position_injective N,Finite.surjective_of_injective (position_injective N)⟩
  intro i
  rfl

theorem short_T : Short (permute ℂ N).toLinearMap := fun x => (energy_permute x).le

theorem short_S : Short (permute ℂ N).symm.toLinearMap := by
  intro x
  have h := energy_permute ((permute ℂ N).symm x)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.ge

theorem twice_inj (X : End ℂ V) (h : Short X) :
    Function.Injective (2 • (1 : End ℂ V) - X : End ℂ V) := by
  rw [← ker_eq_bot,ker_eq_bot']
  intro x hx
  have he : X x = (2:ℂ) • x := by
    rw [LinearMap.sub_apply,LinearMap.smul_apply,End.one_apply,sub_eq_zero] at hx
    simpa only [two_smul] using hx.symm
  have h2 := h x
  rw [he] at h2
  have ht : energy ((2:ℂ) • x) = 4 * energy x := by
    simp only [energy,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,Complex.normSq_mul,Complex.normSq_ofNat]
    norm_num
  rw [ht] at h2
  funext i
  have hl : Complex.normSq (x i) ≤ energy x :=
    Finset.single_le_sum (f := fun j => Complex.normSq (x j))
      (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.mp (by linarith [Complex.normSq_nonneg (x i)])

def separated (a c t s b X : End ℂ V) :=
  (2 • (1 : End ℂ V) - X).comp (row a c t s b)

/-- An explicit one-row polynomial with distinct rank costs for unrestricted
and contractive substitutions at every positive size. -/
theorem separate (N : ℕ) (hn : 0 < N) :
    IsLeast {u | ∃ a c t s b X : End ℂ (Vec ℂ N), u = rk (separated a c t s b X)} 0 ∧
    IsLeast {u | ∃ a c t s b X : End ℂ (Vec ℂ N),
      Short a ∧ Short c ∧ Short t ∧ Short s ∧ Short b ∧ Short X ∧
      u = rk (separated a c t s b X)} 1 := by
  letI : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  refine ⟨⟨⟨0,0,0,0,0,2 • (1 : End ℂ (Vec ℂ N)),?_⟩,fun _ _ => Nat.zero_le _⟩,?_,?_⟩
  · simp [separated]
  · refine ⟨_,_,_,_,_,_,short_A,short_C,short_T,short_S,short_back,Short.one,?_⟩
    have he : (2 • (1 : End ℂ (Vec ℂ N)) - 1) = 1 := by rw [two_smul,add_sub_cancel_right]
    rw [separated,he]
    exact (witness_rank ℂ N hn).symm
  · rintro u ⟨a,c,t,s,b,X,_,_,_,_,_,hX,rfl⟩
    apply Nat.pos_of_ne_zero
    intro hz
    have hf := range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
    have h0 : row a c t s b = 0 := by
      apply LinearMap.ext
      intro x
      apply twice_inj _ hX
      rw [LinearMap.zero_apply,map_zero]
      exact LinearMap.congr_fun hf x
    have hp := row_pos a c t s b
    rw [h0,rk_zero] at hp
    exact Nat.not_succ_le_zero 0 hp

end
end RankGap.Orthogonal
