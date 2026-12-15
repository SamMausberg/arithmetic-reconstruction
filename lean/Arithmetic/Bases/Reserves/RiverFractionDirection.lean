import Arithmetic.Bases.Reserves.RiverFractionMass
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-!
# A direction preserving two systems of integral block sums
-/
noncomputable section
namespace Rota.Girth.River.Fraction
open Set Matroid
open scoped Classical

variable {α ι β : Type*} [Fintype α] [Fintype ι] [Fintype β]
    {M : Matroid α} {c : α → ι} {x y : α → ℝ} {U V F : Set α}

abbrev Target (c : α → ι) (b : α → β) (F : Set α) :=
  ((Fᶜ : Set α) → ℝ) × ((c '' F) → ℝ) × ((b '' F) → ℝ)

def joint (c : α → ι) (b : α → β) (F : Set α) : (α → ℝ) →ₗ[ℝ] Target c b F where
  toFun y := (fun e ↦ y e.val, fun i ↦ mass y (fiber c i.val), fun j ↦ mass y (fiber b j.val))
  map_add' a z := by ext <;> simp [mass,Finset.sum_add_distrib]
  map_smul' r z := by ext <;> simp [mass,Finset.mul_sum]

lemma deficient (c : α → ι) (b : α → β) (hn : F.Nonempty) :
    ¬ Function.Surjective (joint c b F) := by
  intro h
  obtain ⟨y,he⟩ := h (0,fun _ ↦ 1,0)
  have h0 : ∀ e ∉ F, y e = 0 := fun e hn ↦ congrFun (congrArg Prod.fst he) ⟨e,hn⟩
  have h1 : ∀ i : c '' F, mass y (fiber c i.val) = 1 :=
    congrFun (congrArg (fun x ↦ x.2.1) he)
  have h2 : ∀ j : b '' F, mass y (fiber b j.val) = 0 :=
    congrFun (congrArg (fun x ↦ x.2.2) he)
  have hh := (active_total c y h0).trans (active_total b y h0).symm
  simp only [h1,h2,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,mul_zero,
    Nat.cast_eq_zero] at hh
  exact (Fintype.card_pos_iff.mpr (Set.nonempty_coe_sort.mpr (hn.image c))).ne' hh

lemma direction (c : α → ι) (b : α → β) (hn : (fractional x).Nonempty)
    (hc : ∀ i ∈ c '' fractional x, whole x (fiber c i))
    (hb : ∀ j ∈ b '' fractional x, whole x (fiber b j)) :
    ∃ y : α → ℝ, y ≠ 0 ∧ (∀ e ∉ fractional x, y e = 0) ∧
      (∀ i, mass y (fiber c i) = 0) ∧ (∀ j, mass y (fiber b j) = 0) := by
  let F := fractional x
  let g := joint c b F
  have hdim : Module.finrank ℝ (Target c b F) ≤ Module.finrank ℝ (α → ℝ) := by
    have h1 : 2 * Fintype.card (c '' F) ≤ F.ncard := active_count c hc
    have h2 : 2 * Fintype.card (b '' F) ≤ F.ncard := active_count b hb
    have h3 := ncard_add_ncard_compl F
    rw [Nat.card_eq_fintype_card] at h3
    unfold Target
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_pi,
      Module.finrank_pi,Module.finrank_pi,Module.finrank_pi,
      ← Nat.card_eq_fintype_card (α:=↥(Fᶜ : Set α)), Nat.card_coe_set_eq]
    omega
  have hker : LinearMap.ker g ≠ ⊥ := by
    intro h
    have hinj := LinearMap.ker_eq_bot.mp h
    have he := le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj) hdim
    exact deficient c b hn ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hinj)
  obtain ⟨y,hy,hne⟩ := (Submodule.ne_bot_iff _).mp hker
  have he : g y = 0 := hy
  have h0 : ∀ e ∉ F, y e = 0 := fun e hn ↦ congrFun (congrArg Prod.fst he) ⟨e,hn⟩
  refine ⟨y,hne,h0,?_,?_⟩
  · intro i
    by_cases hi : i ∈ c '' F
    · exact congrFun (congrArg (fun x ↦ x.2.1) he) ⟨i,hi⟩
    exact inactive c y h0 i hi
  intro j
  by_cases hj : j ∈ b '' F
  · exact congrFun (congrArg (fun x ↦ x.2.2) he) ⟨j,hj⟩
  exact inactive b y h0 j hj

end Rota.Girth.River.Fraction
