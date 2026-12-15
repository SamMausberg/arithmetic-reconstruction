import Arithmetic.Rank.Operators.RankRatioChoi

/-!
For a square bijection the unrestricted minimum is the reciprocal of
the Choi rank of the inverse. Singular maps give zero at level one.
Hence nonattainment of the unrestricted lower ratio requires a genuine
embedding into a larger matrix algebra.
-/
namespace RankRatio
open RankLinear
open scoped Matrix
noncomputable section
variable {K I J β : Type*} [Field K] [Fintype I] [Fintype J]

theorem rank_positive {X : Mat K I} (h : X ≠ 0) : 0 < X.rank := by
  obtain ⟨A,B,hf⟩ := NCPoly.rank_factors X
  by_contra! hn
  have hi : IsEmpty (Fin X.rank) := ⟨fun i => (Nat.not_lt_of_ge hn (Nat.zero_lt_of_lt i.isLt))⟩
  apply h
  apply hf.trans
  ext i j
  simp [Matrix.mul_apply]

theorem singular (F : Op K I J) (h : ¬Function.Injective F) :
    (0:ℝ) ∈ raw F 1 ∧ IsLeast (allLevels (raw F)) 0 := by
  rw [Function.Injective] at h
  push Not at h
  obtain ⟨U,V,he,hne⟩ := h
  let X : Mat K (I × Fin 1) := (U-V).submatrix (Prod.fst : I × Fin 1 → I) Prod.fst
  have hX : 0 < X.rank := by
    apply rank_positive
    intro h0
    apply hne
    apply sub_eq_zero.mp
    ext i j
    exact congrArg (fun A : Mat K (I × Fin 1) => A (i,0) (j,0)) h0
  have ho : amp (Fin 1) F X = 0 := by
    ext i j
    change F (U-V) i.1 j.1 = 0
    rw [map_sub,he,sub_self,Matrix.zero_apply]
  have hz : (0:ℝ) ∈ raw F 1 := ⟨X,hX,by rw [ho,Matrix.rank_zero,Nat.cast_zero,zero_div]⟩
  refine ⟨hz,⟨1,Nat.one_pos,hz⟩,?_⟩
  rintro _ ⟨_,_,_,_,rfl⟩
  positivity

omit [Fintype I] [Fintype J] in
theorem amp_inverse (F : Op K I J) (G : Op K J I) (h : Function.LeftInverse G F)
    (X : Mat K (I × β)) : amp β G (amp β F X) = X := by
  ext i j
  change G (F (slice X i.2 j.2)) i.1 j.1 = _
  rw [h]
  rfl

theorem choi_max [Nonempty I] (F : Op K I J) :
    IsGreatest (allLevels (raw F)) (choi F).rank := by
  have he := raw_level F (seed K I) (by rw [seed_rank]; exact Nat.one_pos)
  rw [seed_rank,Nat.cast_one,div_one] at he
  refine ⟨⟨_,Fintype.card_pos,he⟩,?_⟩
  rintro _ ⟨_,_,X,hx,rfl⟩
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast choi_upper F X

theorem invertible [Nonempty J] (F : Op K I J) (G : Op K J I)
    (h : Function.LeftInverse G F) (k : Function.LeftInverse F G) :
    0 < (choi G).rank ∧ (1:ℝ)/(choi G).rank ∈ raw F (Fintype.card J) ∧
      IsLeast (allLevels (raw F)) (1/(choi G).rank) := by
  have hp : 0 < (choi G).rank := by
    have hb := choi_upper F (choi G)
    rw [choi,amp_inverse G F k,seed_rank] at hb
    change 1 ≤ (choi F).rank * (choi G).rank at hb
    exact Nat.pos_of_ne_zero (fun he => by rw [he,mul_zero] at hb; omega)
  have he := raw_level F (choi G) hp
  rw [choi,amp_inverse G F k,seed_rank,Nat.cast_one] at he
  refine ⟨hp,he,⟨_,Fintype.card_pos,he⟩,?_⟩
  rintro _ ⟨_,_,X,hx,rfl⟩
  have hb := choi_upper G (amp _ F X)
  rw [amp_inverse F G h] at hb
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast hb

theorem square [Nonempty I] (F : Op K I I) :
    ∃ d ≤ Fintype.card I, 0 < d ∧ ∃ x : ℝ,
      (x = 0 ∨ ∃ q : ℕ, 0 < q ∧ x = 1/q) ∧ x ∈ raw F d ∧
      IsLeast (allLevels (raw F)) x := by
  by_cases h : Function.Injective F
  · let e := LinearEquiv.ofBijective F ⟨h,LinearMap.injective_iff_surjective.mp h⟩
    obtain ⟨hp,h₁,h₂⟩ := invertible F e.symm.toLinearMap e.symm_apply_apply e.apply_symm_apply
    exact ⟨_,le_rfl,Fintype.card_pos,_,Or.inr ⟨_,hp,rfl⟩,h₁,h₂⟩
  · obtain ⟨h₁,h₂⟩ := singular F h
    exact ⟨1,Fintype.card_pos,Nat.one_pos,0,Or.inl rfl,h₁,h₂⟩

end
end RankRatio
