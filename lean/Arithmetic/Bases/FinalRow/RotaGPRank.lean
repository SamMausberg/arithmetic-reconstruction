import Arithmetic.Bases.FinalRow.RotaGPBasic

open Matrix Module Submodule Set
open scoped Classical

noncomputable section
namespace Rota.Field5.GP

variable {K : Type*} [Field K]

section
variable {U W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]

omit [AddCommGroup U] in
lemma range_two (x y : U) : range ![x,y] = ({x,y} : Set U) := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | h)
    · exact ⟨0,rfl⟩
    · have hz : z = y := h
      exact ⟨1,hz.symm⟩

lemma left_span {x y : U} : x ∈ span K {x,y} :=
  subset_span (Or.inl rfl)

lemma right_span {x y : U} : y ∈ span K {x,y} :=
  subset_span (Or.inr rfl)

lemma pair_le {x y : U} {P : Submodule K U} (hx : x ∈ P) (hy : y ∈ P) :
    span K {x,y} ≤ P := by
  apply span_le.2
  rintro z (rfl | h)
  · exact hx
  · change z = y at h
    rwa [h]

lemma rank_two {x y : U} (h : LinearIndependent K ![x,y]) :
    finrank K (span K {x,y}) = 2 := by
  rw [← range_two,finrank_span_eq_card h,Fintype.card_fin]

lemma rank_pair_le (x y : U) : finrank K (span K {x,y}) ≤ 2 := by
  refine (finrank_span_le_card ({x,y} : Set U)).trans ?_
  rw [Set.toFinset_insert,Set.toFinset_singleton]
  exact (Finset.card_insert_le _ _).trans (by simp)

lemma rank_lb {ι : Type*} [Fintype ι] {f : ι → U}
    {P : Submodule K U} [Module.Finite K P]
    (h : LinearIndependent K f) (hf : ∀ i, f i ∈ P) :
    Fintype.card ι ≤ finrank K P := by
  rw [← finrank_span_eq_card h]
  apply Submodule.finrank_mono
  apply span_le.2
  rintro _ ⟨i,rfl⟩
  exact hf i

lemma span_eq_of_rank_two {P : Submodule K U} [Module.Finite K P]
    {x y : U} (hr : finrank K P ≤ 2) (hx : x ∈ P) (hy : y ∈ P)
    (hl : LinearIndependent K ![x,y]) : span K {x,y} = P :=
  Submodule.eq_of_le_of_finrank_le (pair_le hx hy) (by rwa [rank_two hl])

lemma pair_indep {x y : U} (hx : x ≠ 0) (hy : ∀ r : K, r • x ≠ y) :
    LinearIndependent K ![x,y] := by
  apply LinearIndependent.pair_iff.2
  intro a b h
  by_cases hb : b = 0
  · rw [hb, zero_smul, add_zero] at h
    exact ⟨(smul_eq_zero.mp h).resolve_right hx,hb⟩
  exfalso
  apply hy (b⁻¹ * (-a))
  rw [MulAction.mul_smul,neg_smul,← eq_neg_of_add_eq_zero_right h,inv_smul_smul₀ hb]

variable [FiniteDimensional K U] [FiniteDimensional K W]

lemma comap_rank (f : U →ₗ[K] W) (P : Submodule K W) :
    finrank K (P.comap f) ≤ finrank K P + finrank K (LinearMap.ker f) := by
  rw [← LinearMap.finrank_range_add_finrank_ker (f.domRestrict (P.comap f))]
  apply Nat.add_le_add
  · rw [LinearMap.range_domRestrict, Submodule.map_comap_eq]
    exact Submodule.finrank_mono inf_le_right
  · rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_eq]
    exact Submodule.finrank_mono inf_le_right

lemma projected_rank {ι : Type*} [Fintype ι] {f : ι → U} (hf : LinearIndependent K f)
    (π : U →ₗ[K] W) {P : Submodule K W} (hP : ∀ i, π (f i) ∈ P) :
    Fintype.card ι ≤ finrank K P + finrank K (LinearMap.ker π) :=
  (rank_lb (P:=P.comap π) hf hP).trans (comap_rank π P)

end

end Rota.Field5.GP
