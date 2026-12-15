import Arithmetic.Rank.Circuits.AmplifyCore

/-!
Lower bound by a kernel comparison. In place of a dimension argument on
intersections and quotients, take the kernel of the difference between a
linear lift of all private factors and the objective map of one copy.
-/

namespace RankGap.Transfer

open Module Graph922

universe ua ui uk

namespace Joint

noncomputable section

variable {α ι J K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Fintype α] [Fintype J]
  {P : SimpleGraph α} {test : α → Prop}

abbrev Family (v : Joint J α ι → Vertex K V W) := (i : J) → Reduced (inside v i)

def liftAll (v : Joint J α ι → Vertex K V W) : Family v →ₗ[K] W :=
  ∑ i, (lift (inside v i)) ∘ₗ LinearMap.proj i

variable {v : Joint J α ι → Vertex K V W} (fit : Matches (amplify P test ι J) v)
include fit in
theorem read_lift (x : Family v) (j : J) :
    collect (inside v j) (liftAll v x) = (x j).val := by
  simp only [liftAll, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
  rw [Fintype.sum_eq_single j]
  · exact lift_read _ _
  · intro i ij
    funext a
    exact lift_zero (inside v i) (inside v j a).L (cross fit (Ne.symm ij) a) _

variable [Fintype ι]

def compare (v : Joint J α ι → Vertex K V W) (j : J) :
    (Family v × (ι → V)) →ₗ[K] W := (liftAll v).coprod (-(combine (extra v j)))

def surviving (v : Joint J α ι → Vertex K V W) (j : J) :
    LinearMap.ker (compare v j) →ₗ[K] Reduced (inside v j) :=
  LinearMap.proj j ∘ₗ LinearMap.fst K (Family v) (ι → V) ∘ₗ (LinearMap.ker (compare v j)).subtype

theorem kernel_eq {j : J} (x : LinearMap.ker (compare v j)) :
    liftAll v x.val.1 = combine (extra v j) x.val.2 := by
  have h := x.property
  change liftAll v x.val.1 + - combine (extra v j) x.val.2 = 0 at h
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h)

include fit in
theorem surviving_inj (j : J) : Function.Injective (surviving v j) := by
  have vanish (x : LinearMap.ker (compare v j)) (zero : surviving v j x = 0) : x = 0 := by
    have allzero : x.val.1 = 0 := by
      funext i
      by_cases ij : i = j
      · subst i
        exact zero
      · apply Subtype.ext
        rw [← read_lift fit, kernel_eq]
        funext a
        exact combine_killed (extra v j) (inside v i a).L
          (fun b => to_extra fit a b (.inl ij)) _
    have objzero : x.val.2 = 0 := by
      have h := kernel_eq x
      rw [allzero,map_zero] at h
      apply (pack (extra v j) (independent fit j)).Q_inj
      exact h.symm.trans (map_zero _).symm
    exact Subtype.ext (Prod.ext allzero objzero)
  intro x y eq
  apply sub_eq_zero.mp
  exact vanish (x-y) ((map_sub (surviving v j) x y).trans (sub_eq_zero.mpr eq))

include fit in
theorem surviving_killed (j : J) (a : α) (ha : test a)
    (x : LinearMap.ker (compare v j)) :
    (reduce (inside v j) a).L (surviving v j x) = 0 := by
  change (x.val.1 j).val a = 0
  rw [← read_lift fit, kernel_eq]
  exact combine_killed (extra v j) (inside v j a).L
    (fun b => to_extra fit a b (.inr ha)) _

theorem comparison_dim [FiniteDimensional K V] [FiniteDimensional K W] (j : J) :
    (∑ i, finrank K (Reduced (inside v i))) + Fintype.card ι * finrank K V ≤
      finrank K W + finrank K (LinearMap.ker (compare v j)) := by
  have h := LinearMap.finrank_range_add_finrank_ker (compare v j)
  rw [finrank_prod,finrank_pi_fintype,finrank_pi_fintype] at h
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at h
  exact h.ge.trans (Nat.add_le_add_right (Submodule.finrank_le _) _)

end
end Joint

open Joint

variable {α : Type ua} {ι : Type ui} {K : Type uk} [Field K] [Fintype α] [Fintype ι]
  {P : SimpleGraph α} {test : α → Prop} {N base cost C k : ℕ}

private theorem pay_arithmetic (a b c d e g h : ℕ)
    (p : a + b ≤ c) (q : c ≤ d) (r : d + e ≤ g + h) (s : h + cost ≤ e + b) :
    a + cost ≤ g := by omega

set_option maxHeartbeats 600000 in
/-- The repeated graph has the required lower bound. -/
theorem amplify_lower (charge : Charge P test ι K N base cost C) (hk : C < k)
    (M : Blocks (Joint (Fin k) α ι) K N) (hm : FitsGraph (amplify P test ι (Fin k)) M) :
    k * base + cost ≤ M.rank := by
  let v := factor M hm
  have fit : Matches (amplify P test ι (Fin k)) v := factor_matches M hm
  let r := fun i => finrank K (Reduced (inside v i))
  have nz : Nonempty (Fin k) := ⟨⟨0,Nat.zero_lt_of_lt hk⟩⟩
  obtain ⟨j,_,least⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  have sum : k * r j ≤ ∑ i, r i := by
    have b : (∑ _ : Fin k, r j) ≤ ∑ i, r i := Finset.sum_le_sum least
    simpa using b
  have hj := charge (reduce (inside v j)) (reduce_matches (private_fit fit j))
  have atLeast : base ≤ r j := hj.1
  have loss := hj.2 (U := ↥(LinearMap.ker (Joint.compare v j))) (surviving v j) (surviving_inj fit j) (surviving_killed fit j)
  change finrank K (LinearMap.ker (Joint.compare v j)) + cost ≤
    Fintype.card ι * N + C * (r j - base) at loss
  have dim := comparison_dim (v := v) j
  rw [finrank_pi,Fintype.card_fin,factor_size] at dim
  change (∑ i, r i) + Fintype.card ι * N ≤
    M.rank + finrank K (LinearMap.ker (Joint.compare v j)) at dim
  have pay : k * base + C * (r j - base) ≤ k * r j := by
    calc
      _ ≤ k * base + k * (r j - base) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hk.le) _
      _ = _ := by rw [← Nat.mul_add, Nat.add_sub_of_le atLeast]
  exact pay_arithmetic _ _ _ _ _ _ _ pay sum dim loss

end RankGap.Transfer
