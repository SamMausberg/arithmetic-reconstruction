import Arithmetic.Rank.Operators.RankRatioSquare
import Arithmetic.Rank.Operators.RankRatioPairs

/-!
Complete description of the unrestricted amplified ratio set. Only
the lower endpoint can be missing, and it is positive exactly for
injective maps. The upper endpoint always occurs at a bounded level.
-/
namespace RankRatio
open RankLinear RankUniversal.Postfix
noncomputable section
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty I]

theorem interval (F : Op K I J) (x : ℝ) :
    x ∈ values F ↔ RationalValue x ∧ x ≤ (choi F).rank ∧
      (lower F < x ∨ (lower F = x ∧ lower F ∈ values F)) := by
  constructor
  · intro h
    refine ⟨?_,(choi_max F).2 h,?_⟩
    · obtain ⟨_,_,A,hA,rfl⟩ := h
      exact ⟨_,_,hA,rfl⟩
    · rcases ((glb F).1 h).lt_or_eq with he|he
      · exact Or.inl he
      exact Or.inr ⟨he,he.symm ▸ h⟩
  · rintro ⟨hr,hu,hl|⟨rfl,h⟩⟩
    · rcases hu.lt_or_eq with h|h
      · have hex : ∃ y ∈ values F, y < x := by
          by_contra! hh
          exact hl.not_ge ((glb F).2 hh)
        obtain ⟨y,hy,hxy⟩ := hex
        exact interpolate hy (choi_max F).1 hr hxy h
      · rw [h]
        exact (choi_max F).1
    · exact h

theorem left_inverse (F : Op K I J) (G : Op K J I) (h : Function.LeftInverse G F) :
    1 ≤ (choi G).rank * lower F := by
  apply (IsGLB.mul_left (Nat.cast_nonneg (α := ℝ) (choi G).rank) (glb F)).2
  rintro _ ⟨_,⟨_,_,X,hx,rfl⟩,rfl⟩
  have he := choi_upper G (amp _ F X)
  rw [amp_inverse F G h] at he
  dsimp only
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast he

theorem positive (F : Op K I J) : 0 < lower F ↔ Function.Injective F := by
  constructor
  · intro h
    by_contra hn
    have hz := (singular F hn).2
    exact h.not_ge ((glb F).1 hz.1)
  · intro h
    obtain ⟨G,hG⟩ := F.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
    have hl : Function.LeftInverse G F := fun x => congrArg (fun H : Op K I I => H x) hG
    by_contra! hn
    exact (not_le.mpr (show (0:ℝ) < 1 by norm_num))
      ((left_inverse F G hl).trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hn))

end
end RankRatio
