import Arithmetic.Bases.LabelledGirth.RotaGirthAverage
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
/-!
# Finite minimax in the form needed for reserve prices
-/
noncomputable section
namespace Rota.Girth.River.Prices
open Set
open scoped Classical

variable {X Ω : Type*} [Fintype X] [Fintype Ω]

def price (p f : X → ℝ) := ∑ x, p x * f x

def scoring (S : Ω → X → ℝ) : (Ω → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun μ x := ∑ a, μ a * S a x
  map_add' a b := by ext x; simp [add_mul,Finset.sum_add_distrib]
  map_smul' r a := by ext x; simp [Finset.mul_sum,mul_assoc]

lemma separation (K : Set (X → ℝ)) (hk : Convex ℝ K) (hc : IsCompact K)
    (hd : Disjoint K (Ici 0)) :
    ∃ p : X → ℝ, (∀ x, 0 ≤ p x) ∧ ∀ f ∈ K, price p f < 0 := by
  obtain ⟨L,u,v,hu,huv,hv⟩ := geometric_hahn_banach_compact_closed hk hc
    (convex_Ici _) isClosed_Ici hd
  let e : X → X → ℝ := fun i j ↦ if i = j then 1 else 0
  have he : ∀ i j, 0 ≤ e i j := by intro i j; unfold e; split <;> simp
  have h0 := hv 0 (mem_Ici.mpr le_rfl)
  rw [map_zero] at h0
  refine ⟨fun i ↦ L (e i),?_,?_⟩
  · intro i
    by_contra! hi
    have ha : 0 ≤ v / L (e i) := div_nonneg_of_nonpos h0.le hi.le
    have hb := hv ((v / L (e i)) • e i)
      (fun j ↦ mul_nonneg ha (he i j))
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hi.ne] at hb
    exact lt_irrefl v hb
  intro f hf
  have hsum : ∑ i, f i • e i = f := by
    ext x
    simp [Finset.sum_apply,e]
  have hh : L f < 0 := (hu f hf).trans (huv.trans h0)
  rw [← hsum,map_sum] at hh
  simpa [price,mul_comm] using hh

theorem minimax (S : Ω → X → ℝ)
    (h : ∀ p : X → ℝ, (∀ x, 0 ≤ p x) → ∃ a : Ω, 0 ≤ price p (S a)) :
    ∃ μ : Law Ω, ∀ x, 0 ≤ μ.avg (fun a ↦ S a x) := by
  let K := scoring S '' stdSimplex ℝ Ω
  have hk : Convex ℝ K := (convex_stdSimplex ℝ Ω).linear_image _
  have hc : IsCompact K := (isCompact_stdSimplex Ω).image
    (show Continuous (scoring S) from by change Continuous (fun (μ : Ω → ℝ) x ↦ ∑ a, μ a * S a x); fun_prop)
  by_cases hd : Disjoint K (Ici 0)
  · obtain ⟨p,hp,hh⟩ := separation K hk hc hd
    obtain ⟨a,ha⟩ := h p hp
    have he : S a ∈ K := by
      refine ⟨_,ite_eq_mem_stdSimplex ℝ a,?_⟩
      ext x
      simp [scoring]
    exact (ha.not_gt (hh _ he)).elim
  obtain ⟨f,⟨μ,hμ,rfl⟩,h0⟩ := not_disjoint_iff.mp hd
  exact ⟨⟨μ,hμ.1,hμ.2⟩,fun x ↦ h0 x⟩

end Rota.Girth.River.Prices
