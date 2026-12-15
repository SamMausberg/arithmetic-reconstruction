import Arithmetic.Rank.Expansion.RankExpanderProjection

/-!
Round a commuting self-adjoint approximation to a commuting projection.
All equal eigenvalues are rounded together. No estimate on the range of
the original spectrum is needed.
-/

noncomputable section
namespace RankExpander
open Finset Module
open scoped InnerProductSpace

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {n : ℕ}

def spectral (b : Fin n → V) (f : Fin n → ℝ) (p : ℝ → Prop) : Submodule ℂ V where
  carrier := {x | ∀ i, ¬ p (f i) → ⟪b i,x⟫_ℂ = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i hi
    rw [inner_add_right,hx i hi,hy i hi,add_zero]
  smul_mem' := by
    intro c x hx i hi
    rw [inner_smul_right,hx i hi,mul_zero]

lemma spectral_fix {b : Fin n → V} (hb : Orthonormal ℂ b)
    {f : Fin n → ℝ} {p : ℝ → Prop} {i : Fin n} (hi : p (f i)) :
    proj (spectral b f p) (b i) = b i := by
  apply proj_fix
  intro j hj
  exact hb.inner_eq_zero (fun h => hj (h.symm ▸ hi))

lemma spectral_zero {b : Fin n → V} {f : Fin n → ℝ} {p : ℝ → Prop}
    {i : Fin n} (hi : ¬ p (f i)) :
    proj (spectral b f p) (b i) = 0 := by
  apply proj_zero
  rw [Submodule.mem_orthogonal']
  exact fun _ hx => hx i hi

lemma spectral_map {b : Fin n → V} (hn : finrank ℂ V = n) (hb : Orthonormal ℂ b)
    {f : Fin n → ℝ} {A T : End ℂ V} (ha : A.IsSymmetric)
    (he : ∀ i, A (b i) = (f i : ℂ) • b i) (hc : Commute A T)
    {p : ℝ → Prop} {x : V} (hx : x ∈ spectral b f p) :
    T x ∈ spectral b f p := by
  intro i hi
  rw [← expand hn hb x,map_sum,inner_sum]
  apply sum_eq_zero
  intro j _
  rw [map_smul,inner_smul_right]
  by_cases hj : p (f j)
  · have hm : (f i : ℂ) ≠ f j :=
      Complex.ofReal_injective.ne (fun h => hi (h.symm ▸ hj))
    have hv := ha (b i) (T (b j))
    rw [show A (T (b j)) = T (A (b j)) from DFunLike.congr_fun hc.eq _,
      he i,he j,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at hv
    rw [(mul_eq_mul_right_iff.mp hv).resolve_left hm,mul_zero]
  · rw [hx j hj,zero_mul]

lemma spectral_stable {b : Fin n → V} (hn : finrank ℂ V = n) (hb : Orthonormal ℂ b)
    {f : Fin n → ℝ} {A : End ℂ V} (ha : A.IsSymmetric)
    (he : ∀ i, A (b i) = (f i : ℂ) • b i)
    {U : ι → End ℂ V} (hc : ∀ i, Commute A (U i)) (p : ℝ → Prop) :
    Stable U (spectral b f p) := by
  intro i x hx
  have hh : Commute A (U i).adjoint := by
    simpa only [LinearMap.star_eq_adjoint,ha.adjoint_eq] using (hc i).star_star
  exact ⟨spectral_map hn hb ha he (hc i) hx,spectral_map hn hb ha he hh hx⟩

lemma proj_interpolate (X : Submodule ℂ V) (x : V) (a : ℝ) :
    ‖proj X x - (a : ℂ) • x‖ ^ 2 =
      (1-a)^2 * ‖proj X x‖ ^ 2 + a^2 * ‖proj X x - x‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),inner_smul_right,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [proj_symm X x x]
  change ‖proj X x‖ ^ 2 - 2 * ((a : ℂ) * ⟪x,proj X x⟫_ℂ).re + _ =
    _ + a ^ 2 * (‖proj X x‖ ^ 2 - 2 * (⟪x,proj X x⟫_ℂ).re + _)
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,proj_inner]
  ring

lemma min_le_weighted {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (a : ℝ) :
    min x y ≤ 2*((1-a)^2*x+a^2*y) := by
  have h1 := mul_le_mul_of_nonneg_left (min_le_left x y) (sq_nonneg (1-a))
  have h2 := mul_le_mul_of_nonneg_left (min_le_right x y) (sq_nonneg a)
  have h3 := mul_nonneg (sq_nonneg (2*a-1)) (le_min hx hy)
  linarith

theorem round_selfadjoint {U : ι → End ℂ V} {A : End ℂ V}
    (ha : A.IsSymmetric) (hc : ∀ i, Commute A (U i)) (X : Submodule ℂ V) :
    ∃ Y, Stable U Y ∧ hs2 (proj X - proj Y) ≤ 2 * hs2 (proj X - A) := by
  classical
  let n := finrank ℂ V
  let b := ha.eigenvectorBasis rfl
  let f : Fin n → ℝ := ha.eigenvalues rfl
  have he : ∀ i, A (b i) = (f i : ℂ) • b i := ha.apply_eigenvectorBasis rfl
  let s : ℝ → Finset (Fin n) := fun a => univ.filter fun i => f i = a
  let d0 := fun a => ∑ i ∈ s a, ‖proj X (b i)‖ ^ 2
  let d1 := fun a => ∑ i ∈ s a, ‖proj X (b i) - b i‖ ^ 2
  let p : ℝ → Prop := fun a => d1 a ≤ d0 a
  let Y := spectral b f p
  refine ⟨Y,spectral_stable rfl b.orthonormal ha he hc p,?_⟩
  have hmap : ∀ i ∈ univ, f i ∈ univ.image f := fun _ hi => mem_image_of_mem _ hi
  rw [hs2_basis _ rfl b.orthonormal,hs2_basis _ rfl b.orthonormal,
    ← sum_fiberwise_of_maps_to hmap,← sum_fiberwise_of_maps_to hmap
      (fun i => ‖(proj X - A) (b i)‖ ^ 2),mul_sum]
  apply sum_le_sum
  intro a _
  have h0 : 0 ≤ d0 a := sum_nonneg fun _ _ => sq_nonneg _
  have h1 : 0 ≤ d1 a := sum_nonneg fun _ _ => sq_nonneg _
  have hl : (∑ i ∈ s a, ‖(proj X - proj Y) (b i)‖ ^ 2) = min (d0 a) (d1 a) := by
    by_cases hp : p a
    · rw [min_eq_right hp]
      apply sum_congr rfl
      intro i hi
      have hx : p (f i) := (mem_filter.mp hi).2.symm ▸ hp
      rw [LinearMap.sub_apply,show proj Y (b i) = b i from spectral_fix b.orthonormal hx]
    · rw [min_eq_left (le_of_not_ge hp)]
      apply sum_congr rfl
      intro i hi
      have hx : ¬ p (f i) := (mem_filter.mp hi).2.symm ▸ hp
      rw [LinearMap.sub_apply,show proj Y (b i) = 0 from spectral_zero hx,sub_zero]
  have hr : (∑ i ∈ s a, ‖(proj X - A) (b i)‖ ^ 2) =
      (1-a)^2 * d0 a + a^2 * d1 a := by
    unfold d0 d1
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [LinearMap.sub_apply,he i,(mem_filter.mp hi).2,proj_interpolate]
  exact hl.le.trans ((min_le_weighted h0 h1 a).trans_eq (congrArg (2 * ·) hr.symm))

end RankExpander
