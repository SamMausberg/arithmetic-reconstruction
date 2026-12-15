import Arithmetic.Bases.Prefix.DeltaOrdinary

/-!
# A universal aggregate prefix for three exceptional rows

Prescribe n−3 rows to be copies of one basis and the next row to be
an arbitrary basis. These rows can be arranged so that their column
contractions have total rank at least twice the original rank on every
subset. The arrangement works unchanged in any rank-preserving extension.
-/
noncomputable section
open Set Function
universe u v
namespace Rota.Delta

variable {α : Type u} {β : Type v} {n : ℕ} [NeZero n] {M : Matroid α} {B Z : Set α}

/-- The aggregate estimate includes the contracted ranks on both sides,
    so no subtraction of extended natural numbers is needed. -/
def Balanced (M : Matroid α) (C : ZMod n → Set α) : Prop :=
  (∀ i, M.Indep (C i) ∧ (C i).ncard + 2 = n) ∧
  ∀ S, 2 * M.eRk S + ∑ i, M.eRk (C i) ≤ ∑ i, M.eRk (C i ∪ S)

lemma Rank.Models.balanced [Finite α] {R : Rank α} {N : Matroid β} {σ : α → β}
    {t : ZMod n → α} {f : α → α}
    (h : R.Models N σ) (h₅ : 5 ≤ n) (hB : R.Base B)
    (ht : BijOn t univ B) (hf : Matched R B Z f) (hg : Tests R B t f) :
    Balanced N (fun i ↦ σ '' prefColumn B t f i) :=
  ⟨h.column h₅ hB ht hf,h.aggregate h₅ hB ht hf hg⟩

/-- The same arrangement works in every extension preserving the ranks
    on the union of the two given bases. -/
theorem universal_prefix (hr : M.eRank = ↑n) (h₅ : 5 ≤ n)
    (hB : M.IsBase B) (hZ : M.IsBase Z) :
    ∃ (P : Fin (n-3) → ZMod n → α) (z : ZMod n → α),
      (∀ r, BijOn (P r) univ B) ∧ BijOn z univ Z ∧
      ∀ {β : Type v} (N : Matroid β) (σ : α → β), InjOn σ (B ∪ Z) →
        N.eRank = ↑n → (∀ A ⊆ B ∪ Z, N.eRk (σ '' A) = M.eRk A) →
        Balanced N (fun i ↦ σ '' prefixSet P z i) := by
  let U := B ∪ Z
  have hf {A : Set α} (hA : M.IsBase A) : A.Finite := by
    rw [← encard_lt_top_iff,hA.encard_eq_eRank,hr]
    exact ENat.coe_lt_top _
  letI : Finite U := finite_coe_iff.mpr ((hf hB).union (hf hZ))
  have hb : B ⊆ U := subset_union_left
  have hz : Z ⊆ U := subset_union_right
  have hu : M.eRk U = M.eRank :=
    (M.eRk_le_eRank _).antisymm (hB.eRk_eq_eRank.ge.trans (M.eRk_mono hb))
  let e : U → α := Subtype.val
  let R := Rank.supported M U
  have he {A : Set α} (ha : A ⊆ U) : e '' (e ⁻¹' A) = A :=
    image_preimage_eq_of_subset (by rw [show range e = U from Subtype.range_val]; exact ha)
  have hbij {A : Set α} (ha : A ⊆ U) : BijOn e (e ⁻¹' A) A := by
    have hh := (show Injective e from Subtype.val_injective).injOn (s := e ⁻¹' A)
    have hh' := hh.bijOn_image
    rwa [he ha] at hh'
  have hbase {A : Set α} (ha : A ⊆ U) (hA : M.IsBase A) : R.Base (e ⁻¹' A) :=
    (Rank.supported_base hu _).mpr (by change M.IsBase (e '' (e ⁻¹' A)); rw [he ha]; exact hA)
  have htotal : R univ = n := ENat.coe_inj.mp ((Rank.supported_univ hu).trans hr)
  have hb' := hbase hb hB
  obtain ⟨t,f,ht,hf',hg⟩ :=
    ordered ((R.base_ncard hb').trans htotal) h₅ hb' (hbase hz hZ)
  refine ⟨fun r ↦ e ∘ ordinary t r,e ∘ f ∘ t,fun r ↦ (hbij hb).comp (ordinary_bij ht r),
    (hbij hz).comp (hf'.1.comp ht),?_⟩
  intro β N σ hσ hr' he'
  have h : R.Models N (σ ∘ e) := by
    refine ⟨fun x y hh ↦ Subtype.ext (hσ x.property y.property hh),?_,?_⟩
    · intro A
      have hs : e '' A ⊆ B ∪ Z := by rintro _ ⟨x,_,rfl⟩; exact x.property
      rw [show (σ ∘ e) '' A = σ '' (e '' A) from (image_image σ e A).symm,he' _ hs]
      exact (Rank.supported_cast M A).symm
    · rw [htotal,hr']
  simp_rw [prefix_image h₅ ht,image_image]
  exact h.balanced h₅ hb' ht hf' hg

/-- A universal aggregate prefix in a single ambient matroid. -/
theorem balanced_prefix (hr : M.eRank = ↑n) (h₅ : 5 ≤ n)
    (hB : M.IsBase B) (hZ : M.IsBase Z) :
    ∃ (P : Fin (n-3) → ZMod n → α) (z : ZMod n → α),
      (∀ r, BijOn (P r) univ B) ∧ BijOn z univ Z ∧ Balanced M (prefixSet P z) := by
  obtain ⟨P,z,hp,hz,h⟩ := universal_prefix.{u,u} hr h₅ hB hZ
  refine ⟨P,z,hp,hz,?_⟩
  simpa using h M id injective_id.injOn hr (fun A _ ↦ by simp)

end Rota.Delta
