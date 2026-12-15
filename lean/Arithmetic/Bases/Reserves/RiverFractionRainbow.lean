import Arithmetic.Bases.Reserves.RiverFractionLaw
/-!
# Fractional rainbow bases, in labelled form
-/
noncomputable section
namespace Rota.Girth.River.Fraction
open Set Matroid
open scoped Classical

variable {α ι β : Type*} [Fintype α] [Fintype ι] [Fintype β]
    {M : Matroid α} {c : α → ι} {x y : α → ℝ} {U V F : Set α}

open Pair

def colors (c : α → ι) : Rank α where
  val U := (c '' U).ncard
  bound _ := ncard_image_le
  submod U V := by
    rw [image_union]
    have hh := ncard_union_add_ncard_inter (c '' U) (c '' V)
    have he : c '' (U ∩ V) ⊆ (c '' U) ∩ (c '' V) :=
      subset_inter (image_mono inter_subset_left) (image_mono inter_subset_right)
    have := ncard_le_ncard he
    omega

lemma mass_mono (hx : ∀ e, 0 ≤ x e) (hu : U ⊆ V) : mass x U ≤ mass x V := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (by simpa using hu) (fun e _ _ ↦ hx e)

lemma color_fit (hx : ∀ e, 0 ≤ x e) (hc : ∀ i, mass x (fiber c i) = 1) :
    Fits (colors c) x := by
  have hh : ∀ U : Set α, mass x U ≤ (colors c).val U := by
    intro U
    change mass x U ≤ ((c '' U).ncard : ℝ)
    have hsum : (∑ i, if i ∈ (c '' U).toFinset then (1 : ℝ) else 0) = ((c '' U).ncard : ℝ) := by
      rw [Finset.sum_boole,ncard_eq_toFinset_card']; congr 2; ext i; simp
    rw [← mass_parts x c U,← hsum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ∈ c '' U
    · rw [if_pos (mem_toFinset.mpr hi),← hc i]
      exact mass_mono hx inter_subset_left
    have he : fiber c i ∩ U = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro e he
      exact hi ⟨e,he.2,he.1⟩
    rw [he,mass_empty,if_neg (fun h ↦ hi (mem_toFinset.mp h))]
  refine ⟨hx,hh,le_antisymm (hh univ) ?_⟩
  change ((c '' univ).ncard : ℝ) ≤ mass x univ
  have hl := ncard_le_ncard (subset_univ (c '' univ))
  rw [ncard_univ,Nat.card_eq_fintype_card] at hl
  rw [← mass_rows x c]
  simp only [hc,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  exact_mod_cast hl

/-- An arbitrary nonnegative vector of row totals one satisfying the
matroid rank inequalities is the expectation of a rainbow basis. -/
theorem rainbow_law (hr : rk M univ = Fintype.card ι)
    (hx : ∀ e, 0 ≤ x e) (hc : ∀ i, mass x (fiber c i) = 1)
    (hm : ∀ U, mass x U ≤ rk M U) :
    ∃ μ : Law {U // Rainbow M c U}, ∀ e, μ.avg (fun a ↦ vec a.val e) = x e := by
  have hmat : Fits (mat M) x := by
    refine ⟨hx,hm,?_⟩
    change mass x univ = (rk M univ : ℝ)
    rw [← mass_rows x c,hr]
    simp [hc]
  apply decomposition hmat (color_fit hx hc) (Rainbow M c) _
    (fun U h ↦ base_size h.base)
  intro U h g
  exact ⟨mat_base h,injOn_of_ncard_image_eq (vec_full g).symm⟩

end Rota.Girth.River.Fraction
