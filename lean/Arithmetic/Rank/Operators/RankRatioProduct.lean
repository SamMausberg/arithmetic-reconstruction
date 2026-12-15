import Arithmetic.Rank.Operators.RankRatioTensor

/-!
The complete ratio set multiplies, including every attainable interior
point. In the positive case the lower endpoint is attained exactly when
both individual lower endpoints are attained.
-/
namespace RankRatio
noncomputable section
variable {K I J L M : Type*} [Field K] [Fintype I] [Fintype J] [Fintype L] [Fintype M]
  [Nonempty I] [Nonempty L] (F : Op K I J) (G : Op K L M)

omit [Nonempty L] in
theorem field_product (z : ℝ) :
    z ∈ values (product F G) ↔ ∃ x ∈ values F, ∃ y ∈ values G, z = x*y :=
  ⟨factor F G,fun ⟨_,hx,_,hy,e⟩ => e.symm ▸ times hx hy⟩

theorem product_lower : lower (product F G) = lower F * lower G := by
  have hg := (glb G).2 (nonnegative G)
  apply le_antisymm
  · apply (IsGLB.mul_right hg (glb F)).2
    rintro _ ⟨x,hx,rfl⟩
    apply (IsGLB.mul_left (nonnegative F hx) (glb G)).2
    rintro _ ⟨y,hy,rfl⟩
    exact (glb _).1 (times hx hy)
  · apply (glb _).2
    intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := factor F G hx
    exact mul_le_mul ((glb F).1 hu) ((glb G).1 hv) hg (nonnegative F hu)

theorem product_upper : (choi (product F G)).rank = (choi F).rank * (choi G).rank := by
  suffices ((choi (product F G)).rank:ℝ) = (choi F).rank * ((choi G).rank:ℝ) by
    exact_mod_cast this
  apply (choi_max _).unique
  refine ⟨times (choi_max _).1 (choi_max _).1,?_⟩
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := factor F G hz
  exact mul_le_mul ((choi_max F).2 hx) ((choi_max G).2 hy) (nonnegative G hy)
    (Nat.cast_nonneg _)

theorem attainment (hf : Function.Injective F) (hg : Function.Injective G) :
    lower (product F G) ∈ values (product F G) ↔
      lower F ∈ values F ∧ lower G ∈ values G := by
  rw [product_lower]
  constructor
  · intro h
    obtain ⟨x,hx,y,hy,he⟩ := factor F G h
    have hxf := (glb F).1 hx
    have hyg := (glb G).1 hy
    have hfp := (positive F).mpr hf
    have hgp := (positive G).mpr hg
    constructor
    · rcases hxf.lt_or_eq with hl|hl
      · exact False.elim ((mul_lt_mul_of_pos_right hl hgp).trans_le
          (mul_le_mul_of_nonneg_left hyg (hfp.trans hl).le) |>.ne <| he)
      · rwa [hl]
    · rcases hyg.lt_or_eq with hl|hl
      · exact False.elim ((mul_lt_mul_of_pos_left hl hfp).trans_le
          (mul_le_mul_of_nonneg_right hxf (hgp.trans hl).le) |>.ne <| he)
      · rwa [hl]
  · exact fun h => times h.1 h.2

end
end RankRatio
