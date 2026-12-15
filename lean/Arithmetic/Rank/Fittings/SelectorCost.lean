import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Spare coordinates for fixed selectors

With the three selector maps fixed, the test columns on the private axes
are parametrized by ker T, where T = c⁻¹ba - 1. Its rows annihilate range T.
Their pairing is ordinary evaluation. The same calculation works when
the row condition uses another map T'. This also covers the compression
of an invertible map and the corresponding block of its inverse.
-/

noncomputable section
namespace RankGap.Selector

open Module LinearMap Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- These are the private column and row maps R, L and the extra maps B, A. -/
def Paired (T T' : V →ₗ[K] V) (d : ℕ) : Prop :=
  ∃ (R L : V →ₗ[K] V) (B : V →ₗ[K] (Fin d → K)) (A : (Fin d → K) →ₗ[K] V),
    (∀ x, T (R x) = 0) ∧ (∀ x, L (T' x) = 0) ∧ (∀ x, L (R x) + A (B x) = x)

/-- A product test uses the same map on both sides of the pairing. -/
def Fits (T : V →ₗ[K] V) (d : ℕ) : Prop := Paired T T d

/-- A complement W to the radical of the pairing, and a complement Z to
W in the ambient space containing the entire forbidden image. -/
theorem split (E I : Submodule K V) :
    ∃ W Z : Submodule K V, W ≤ E ∧ I ≤ Z ∧
      IsCompl W Z ∧ Disjoint (E ⊓ I) W ∧ (E ⊓ I) ⊔ W = E := by
  obtain ⟨M,hM⟩ := (E ⊓ I).exists_isCompl
  let W := M ⊓ E
  have hd : Disjoint (E ⊓ I) W := hM.disjoint.mono_right inf_le_left
  have hw : W ≤ E := inf_le_right
  have hs : (E ⊓ I) ⊔ W = E := by
    rw [show W = M ⊓ E from rfl, ← sup_inf_assoc_of_le M (show E ⊓ I ≤ E from inf_le_left),
        hM.sup_eq_top, top_inf_eq]
  have hwi : W ⊓ I = ⊥ := by
    rw [← hd.symm.eq_bot, ← inf_assoc, inf_eq_left.mpr hw]
  obtain ⟨C,hC⟩ := (W ⊔ I).exists_isCompl
  refine ⟨W, I ⊔ C, hw, le_sup_left, ?_, hd, hs⟩
  constructor
  · rw [disjoint_iff]
    have ht : (W ⊔ I) ⊓ (I ⊔ C) = I := by
      rw [inf_comm, sup_inf_assoc_of_le C (show I ≤ W ⊔ I from le_sup_right),
        hC.symm.inf_eq_bot, sup_bot_eq]
    apply bot_unique
    calc
      W ⊓ (I ⊔ C) ≤ W ⊓ ((W ⊔ I) ⊓ (I ⊔ C)) :=
        le_inf inf_le_left (le_inf (inf_le_left.trans le_sup_left) inf_le_right)
      _ = ⊥ := by rw [ht, hwi]
  · rw [codisjoint_iff, ← sup_assoc, hC.sup_eq_top]

variable [FiniteDimensional K V]

/-- Extend coordinates by zero, with the inverse given by restriction. -/
theorem coordinates {d : ℕ} (h : finrank K V ≤ d) :
    ∃ (f : V →ₗ[K] (Fin d → K)) (g : (Fin d → K) →ₗ[K] V), ∀ x, g (f x) = x := by
  let e := (Module.finBasis K V).equivFun
  let f : V →ₗ[K] (Fin d → K) := LinearMap.pi fun i =>
    if hi : i.val < finrank K V then (LinearMap.proj ⟨i.val, hi⟩) ∘ₗ e.toLinearMap else 0
  let g := e.symm.toLinearMap ∘ₗ
    (LinearMap.pi fun i : Fin (finrank K V) => (LinearMap.proj (Fin.castLE h i) :
      (Fin d → K) →ₗ[K] K))
  refine ⟨f, g, fun x => ?_⟩
  apply e.injective
  change e (e.symm (fun i => f x (Fin.castLE h i))) = e x
  rw [e.apply_symm_apply]
  funext i
  simp only [f, LinearMap.pi_apply, Fin.coe_castLE, dif_pos i.isLt]
  rfl

/-- The rank defect and the dimension of the radical are both charged. -/
def cost (T : V →ₗ[K] V) : ℕ :=
  finrank K (range T) + finrank K (ker T ⊓ range T : Submodule K V)

theorem paired_iff (T T' : V →ₗ[K] V) (d : ℕ) : Paired T T' d ↔
    finrank K (range T) + finrank K (ker T ⊓ range T' : Submodule K V) ≤ d := by
  obtain ⟨W,Z,hw,hz,hc,hd,hs⟩ := split (ker T) (range T')
  have h₁ := finrank_sup_add_finrank_inf_eq (ker T ⊓ range T') W
  rw [hs, hd.eq_bot, finrank_bot] at h₁
  have h₂ := finrank_range_add_finrank_ker T
  have h₃ := finrank_add_eq_of_isCompl hc
  have hcost : finrank K (range T) + finrank K (ker T ⊓ range T' : Submodule K V) =
      finrank K Z := by omega
  rw [hcost]
  constructor
  · rintro ⟨R,L,B,A,hR,hL,hI⟩
    have span : W.map L ⊔ range A = ⊤ := by
      apply top_unique
      intro x _
      have hx : R x ∈ (ker T ⊓ range T') ⊔ W := by rw [hs]; exact hR x
      obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hx
      obtain ⟨z,hz'⟩ := hu.2
      have e : L (R x) = L v := by rw [← he, map_add, ← hz', hL, zero_add]
      refine Submodule.mem_sup.mpr ⟨L v, ⟨v,hv,rfl⟩, A (B x), ⟨_,rfl⟩, ?_⟩
      rw [← e, hI]
    have h₄ := finrank_sup_add_finrank_inf_eq (W.map L) (range A)
    rw [span, finrank_top] at h₄
    have h₅ := Submodule.finrank_map_le L W
    have h₆ := finrank_range_le A
    rw [finrank_fin_fun] at h₆
    omega
  · intro h
    obtain ⟨f,g,hfg⟩ := coordinates h
    refine ⟨hc.projection, hc.projection, f ∘ₗ Z.linearProjOfIsCompl W hc.symm,
      Z.subtype ∘ₗ g, fun x => ?_, fun x => ?_, fun x => ?_⟩
    · exact hw (hc.projection_apply_mem x)
    · exact hc.projection_apply_eq_zero_iff.mpr (hz ⟨x,rfl⟩)
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, hfg,
        (hc.projection_eq_self_iff _).mpr (hc.projection_apply_mem x)]
      exact hc.projection_add_projection_eq_self x

theorem fits_iff (T : V →ₗ[K] V) (d : ℕ) : Fits T d ↔ cost T ≤ d :=
  paired_iff T T d

theorem cost_le (T : V →ₗ[K] V) : cost T ≤ 2 * finrank K (range T) := by
  rw [cost, two_mul]
  exact Nat.add_le_add_left (Submodule.finrank_mono inf_le_right) _

/-- The private test maps can be chosen independently. All the extra maps
factor through the same space, since distinct tests have no cross constraint. -/
theorem shared {ι : Type*} (T : ι → V →ₗ[K] V) (d : ℕ) :
    (∀ i, Fits (T i) d) ↔ ∀ i, cost (T i) ≤ d :=
  forall_congr' fun i => fits_iff (T i) d


omit [FiniteDimensional K V]
/-- No second contribution when the zero eigenvalue is semisimple. -/
theorem cost_of_disjoint (T : V →ₗ[K] V) (h : Disjoint (ker T) (range T)) :
    cost T = finrank K (range T) := by
  rw [cost, h.eq_bot, finrank_bot, add_zero]

/-- In particular, in characteristic two the difference between the
identity and a transposition pays twice for its one-dimensional image. -/
theorem cost_of_square_zero (T : V →ₗ[K] V) (h : ∀ x, T (T x) = 0) :
    cost T = 2 * finrank K (range T) := by
  have hi : range T ≤ ker T := by
    rintro _ ⟨x,rfl⟩
    exact h x
  rw [cost, inf_eq_right.mpr hi, two_mul]

theorem cost_of_involution (S : V →ₗ[K] V) (h : ∀ x, S (S x) = x)
    (twice : (2 : K) = 0) :
    cost (S - LinearMap.id) = 2 * finrank K (range (S - LinearMap.id)) := by
  apply cost_of_square_zero
  intro x
  simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, h]
  have ht : ∀ a : V, a + a = 0 := fun a => by rw [← two_smul K, twice, zero_smul]
  rw [sub_sub_eq_add_sub, sub_add_eq_add_sub, ht, sub_sub, ht, sub_zero]

end RankGap.Selector
