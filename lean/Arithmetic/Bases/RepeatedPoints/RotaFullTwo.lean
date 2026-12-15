import Arithmetic.Bases.RepeatedPoints.RotaFullProtect

/-! Two independent choices of gap halves that protect large cuts.
A minimizer localizes the exceptional choices in a short interval. -/
noncomputable section
open scoped Classical
namespace Rota.Full
open Girth Set

variable {β ι : Type*} [Fintype β] [Fintype ι] {M : Matroid β}
  {F U V : Set β} {T : ι → Set β} {b c a : ℕ}

theorem two_protections (hm : M.E = univ) (hf : Closed M F)
    (ha : a ≤ rk M F) (ht : ∀ i, T i ⊆ F) (hu : U ⊆ F) (hv : V ⊆ U)
    (hb : 0 < b) (hc : 2*b ≤ c)
    (hcut : ∀ G, Closed M G → G ⊆ F → a ≤ rk M G →
      2*c*(rk M F - rk M G) ≤ loss T G + b * (U \ G).ncard)
    (hlow : ∀ G, Closed M G → G ⊆ F → V ⊆ G → rk M G < a →
      2*c*(rk M F - a) ≤ loss T G) :
    ∃ P : Bool → Set β, (∀ i, P i ⊆ U \ V) ∧ Disjoint (P false) (P true) ∧
      (∀ i, (P i).ncard ≤ rk M F - a) ∧
      ∀ i G, Closed M G → G ⊆ F → V ⊆ G → P i ⊆ G → a ≤ rk M G →
        c * (rk M F - rk M G) ≤ loss T G := by
  let A := {Y | Closed M Y ∧ Y ⊆ F ∧ V ⊆ Y ∧ a ≤ rk M Y}
  have h₀ : F ∈ A := ⟨hf,Subset.rfl,hv.trans hu,ha⟩
  obtain ⟨Y,⟨hy,hyf,hvy,hay⟩,hmin⟩ :=
    minimum (show A.Nonempty from ⟨_,h₀⟩) (fun Y => loss T Y + c * rk M Y)
  obtain ⟨P,hs,hd,hn,hp⟩ := protection hm hf ht hu hb hc hcut hy hyf hay
  refine ⟨P,fun i => (hs i).trans (diff_subset_diff_right hvy),hd,
    fun i => (hn i).trans (Nat.sub_le_sub_left hay _),?_⟩
  intro i G hg hgf hvg hpg hag
  have hcl := closed_inter hm hy hg
  have hsub : Y ∩ G ⊆ F := inter_subset_left.trans hyf
  have hin := subset_inter hvy hvg
  by_cases h : a ≤ rk M (Y ∩ G)
  · have ht' := cost_step hm T G (hmin _ ⟨hcl,hsub,hin,h⟩)
    have hh := include_cl hm (Y ∪ G)
    have he := hp i (M.closure (Y ∪ G)) (closed_closure _ _)
      (subset_union_left.trans hh) (close_le hf (union_subset hyf hgf))
      (hpg.trans (subset_union_right.trans hh))
    rw [Nat.mul_sub]
    exact Nat.sub_le_iff_le_add.mpr (he.trans ht')
  have he := hlow (Y ∩ G) hcl hsub hin (lt_of_not_ge h)
  have hh := hmin F h₀
  rw [loss_inside ht] at hh
  have h₁ := loss_modular T Y G
  have h₂ := Nat.mul_le_mul_left c hay
  have h₃ := Nat.mul_le_mul_left c hag
  rw [mul_assoc 2,Nat.mul_sub] at he
  rw [Nat.mul_sub]
  omega

end Rota.Full
