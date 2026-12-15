import Arithmetic.Bases.Reserves.RiverFractionRainbow
/-!
# Fractional completion of a fixed reserve
-/
noncomputable section
namespace Rota.Girth.River.Fraction
open Set Matroid
open scoped Classical

variable {α ι β : Type*} [Fintype α] [Fintype ι] [Fintype β]
    {M : Matroid α} {c : α → ι} {x y : α → ℝ} {U V F : Set α}

open Pair
variable {τ : Type*} [Fintype τ] {n k : ℕ} {R : τ → Set α}

def residue (k : ℕ) (R : τ → Set α) (e : α) := (k : ℝ) - ∑ a, vec (R a) e

omit [Fintype α] in
lemma one_hit (h : Data M c n) (hr : Rainbow M c U) (i : ι) :
    (U ∩ fiber c i).ncard = 1 := by
  have he : c '' U = univ := by
    apply eq_of_subset_of_ncard_le (subset_univ _)
    rw [ncard_image_of_injOn hr.inj,base_size hr.base,h.rank,ncard_univ,
      Nat.card_eq_fintype_card,h.rows]
  obtain ⟨e,heU,rfl⟩ := show i ∈ c '' U by rw [he]; simp
  have hs : U ∩ fiber c (c e) = {e} := by
    ext f
    exact ⟨fun hf ↦ hr.inj hf.1 heU hf.2,by rintro rfl; exact ⟨heU,rfl⟩⟩
  simp [hs]

lemma residue_mass (k : ℕ) (R : τ → Set α) (U : Set α) :
    mass (residue k R) U = (k : ℝ) * U.ncard - ∑ a, ((R a ∩ U).ncard : ℝ) := by
  unfold mass residue
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← ncard_eq_toFinset_card',
    mul_comm, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl (fun a _ ↦ vec_mass _ _)

lemma residue_row (h : Data M c n) (hr : ∀ a, Rainbow M c (R a)) (k : ℕ) (i : ι) :
    mass (residue k R) (fiber c i) = (k : ℝ) * n - Fintype.card τ := by
  rw [residue_mass,base_size (h.base i),h.rank]
  simp [fun a ↦ one_hit h (hr a) i]

lemma residue_cap (h : Data M c n) (hr : ∀ a, Rainbow M c (R a))
    (hl : ∑ a, loss M (R a) U ≤ k * (n * rk M U - U.ncard)) :
    mass (residue k R) U ≤ ((k : ℝ) * n - Fintype.card τ) * rk M U := by
  have hd : U.ncard ≤ n * rk M U := by
    have hv : ∑ i, (fiber c i ∩ U).ncard = U.ncard := by
      rw [Regular.count_all _ c]
      apply Finset.sum_congr rfl
      intro l _
      rw [Set.inter_comm]
      rfl
    have hh := Finset.sum_congr (s₁:=Finset.univ) rfl (fun l _ ↦ h.gap_eq U l)
    rw [Finset.sum_add_distrib,hv,Finset.sum_const,Finset.card_univ,h.rows,smul_eq_mul] at hh
    omega
  have he : (∑ a, (loss M (R a) U : ℝ)) ≤ (k : ℝ) * ((n * rk M U - U.ncard : ℕ) : ℝ) := by
    exact_mod_cast hl
  have hloss : ∀ a, (loss M (R a) U : ℝ) = (rk M U : ℝ) - (R a ∩ U).ncard := by
    intro a
    have hg := rk_mono M (show R a ∩ U ⊆ U from inter_subset_right)
    rw [rk_of_indep ((hr a).base.indep.subset inter_subset_left)] at hg
    exact Nat.cast_sub hg
  simp only [hloss,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Nat.cast_sub hd,Nat.cast_mul] at he
  rw [residue_mass]
  linarith only [he]

def Test (M : Matroid α) (U : Set α) := Closed M U ∨ ∃ e, U = univ \ {e}

lemma reserve_fits (h : Data M c n) (hr : ∀ a, Rainbow M c (R a))
    (hk : Fintype.card τ < k * n)
    (hl : ∀ U, Test M U → ∑ a, loss M (R a) U ≤ k * (n * rk M U - U.ncard)) :
    (∀ e, 0 ≤ residue k R e) ∧
      ∀ U, mass (residue k R) U ≤ ((k : ℝ) * n - Fintype.card τ) * rk M U := by
  let t := (k : ℝ) * n - Fintype.card τ
  have ht : 0 < t := sub_pos.mpr (by exact_mod_cast hk)
  have he : mass (residue k R) univ = t * n := by
    rw [← mass_rows _ c]
    simp only [residue_row h hr, Finset.sum_const,Finset.card_univ,h.rows,nsmul_eq_mul]
    exact mul_comm _ _
  have h0 : ∀ e, 0 ≤ residue k R e := by
    intro e
    let W := (univ \ {e} : Set α)
    have hw := residue_cap h hr (hl W (Or.inr ⟨e,rfl⟩))
    have hle : (rk M W : ℝ) ≤ n := by
      exact_mod_cast (rk_mono M (subset_univ W)).trans_eq h.rank
    have hh : mass (residue k R) W ≤ t * n := hw.trans (mul_le_mul_of_nonneg_left hle ht.le)
    unfold W at hh
    rw [mass_diff _ (subset_univ _),mass_single,he] at hh
    linarith
  refine ⟨h0,?_⟩
  intro U
  have hsub := M.subset_closure U (by simp [h.ground])
  have hh := (mass_mono h0 hsub).trans (residue_cap h hr (hl _ (Or.inl (closed_closure M U))))
  rwa [rk_closure] at hh

/-- A reserve meeting the flat and deletion inequalities can be extended
fractionally to the entire target multiplicity vector. -/
theorem reserve_completion (h : Data M c n) (hr : ∀ a, Rainbow M c (R a))
    (hk : Fintype.card τ < k * n)
    (hl : ∀ U, Test M U → ∑ a, loss M (R a) U ≤ k * (n * rk M U - U.ncard)) :
    ∃ μ : Law {U // Rainbow M c U}, ∀ e,
      (∑ a, vec (R a) e) + ((k : ℝ) * n - Fintype.card τ) *
        μ.avg (fun a ↦ vec a.val e) = k := by
  let t := (k : ℝ) * n - Fintype.card τ
  have ht : 0 < t := sub_pos.mpr (by exact_mod_cast hk)
  let x := fun e ↦ t⁻¹ * residue k R e
  have hm : ∀ U, mass x U = t⁻¹ * mass (residue k R) U := by
    intro U
    simp [x,mass,Finset.mul_sum]
  obtain ⟨h0,hcap⟩ := reserve_fits h hr hk hl
  have hx : ∀ e, 0 ≤ x e := fun e ↦ mul_nonneg (inv_nonneg.mpr ht.le) (h0 e)
  have hrow : ∀ i, mass x (fiber c i) = 1 := by
    intro i
    rw [hm,residue_row h hr]
    exact inv_mul_cancel₀ ht.ne'
  have hbound : ∀ U, mass x U ≤ rk M U := by
    intro U
    rw [hm,inv_mul_le_iff₀ ht]
    exact hcap U
  obtain ⟨μ,hμ⟩ := rainbow_law (h.rank.trans h.rows.symm) hx hrow hbound
  refine ⟨μ,?_⟩
  intro e
  rw [hμ]
  change _ + t * (t⁻¹ * residue k R e) = _
  rw [mul_inv_cancel_left₀ ht.ne']
  unfold residue
  ring

end Rota.Girth.River.Fraction
