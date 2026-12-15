import Arithmetic.Bases.Reserves.RiverUncross
/-!
# A simultaneous law from upper-level tests
-/
noncomputable section
namespace Rota.Girth.River.Prices
open Set
open scoped Classical

variable {α Ω : Type*} [Fintype α] [Fintype Ω]

def weights (q : Set α → ℝ) (x : α) : ℝ :=
  ∑ V, if x ∈ V then q V else 0

lemma threshold {q : Set α → ℝ} (hq : ∀ U, 0 ≤ q U) (hc : chain q)
    (U : Set α) (hu : 0 < q U) :
    ∃ t : ℝ, U = {x | t ≤ weights q x} := by
  let t : ℝ := ∑ V, if U ⊆ V then q V else 0
  refine ⟨t,?_⟩
  ext x
  change x ∈ U ↔ t ≤ weights q x
  constructor
  · intro hx
    apply Finset.sum_le_sum
    intro V _
    by_cases he : U ⊆ V
    · simp [he,he hx]
    simp [he,ite_nonneg,hq]
  intro h
  by_contra hx
  apply h.not_gt
  refine Finset.sum_lt_sum ?_ ⟨U,Finset.mem_univ _,?_⟩
  · intro V _
    by_cases hv : x ∈ V
    · by_cases hp : 0 < q V
      · have he := (hc U V hu hp).resolve_right (fun h ↦ hx (h hv))
        simp [hv,he]
      simp [le_antisymm (not_lt.mp hp) (hq V)]
    simp [hv,ite_nonneg,hq]
  simp [hx,hu]

/-- Submodular scores only have to be tested on the upper levels of one
weighting at a time. The response can use any common number of choices. -/
theorem simultaneous (S : Ω → Set α → ℝ) (hs : ∀ a, Submodular (S a))
    {K : Type*} [Fintype K] [Nonempty K]
    (hw : ∀ w : α → ℝ, ∃ A : K → Ω,
      ∀ t, 0 ≤ ∑ z, S (A z) {x | t ≤ w x}) :
    ∃ μ : Law Ω, ∀ U, 0 ≤ μ.avg (fun a ↦ S a U) := by
  apply minimax
  intro p hp
  obtain ⟨q,hq,hle,hc⟩ := uncross S hs p hp
  obtain ⟨A,hA⟩ := hw (weights q)
  have hsum : 0 ≤ ∑ z, price q (S (A z)) := by
    unfold price
    rw [Finset.sum_comm]
    apply Finset.sum_nonneg
    intro U _
    rw [← Finset.mul_sum]
    rcases (hq U).eq_or_lt with he|hu
    · simp [← he]
    obtain ⟨t,rfl⟩ := threshold hq hc U hu
    exact mul_nonneg hu.le (hA t)
  by_contra! hn
  have hh := Finset.sum_lt_sum_of_nonempty (s:=Finset.univ)
    (g:=fun _ : K ↦ (0 : ℝ)) Finset.univ_nonempty
    (fun z _ ↦ (hle (A z)).trans_lt (hn (A z)))
  rw [Finset.sum_const_zero] at hh
  exact hsum.not_gt hh

end Rota.Girth.River.Prices
