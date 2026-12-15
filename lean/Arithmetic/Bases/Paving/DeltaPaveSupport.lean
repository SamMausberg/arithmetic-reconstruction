import Arithmetic.Bases.Paving.DeltaPaveBasics
import Arithmetic.Bases.Prefix.DeltaLastComplete

/-! Lift the common-intersection criterion to a fixed, possibly infinite, ambient matroid. -/
noncomputable section
open scoped Classical
open Set Function
namespace Rota.Delta.Pave

variable {α ι : Type*} {n : ℕ} {M : Matroid α} {R : Rank α} {U : Set α}
    {B : ι → Set α} {A : ι → Fin n → α}

def Paving (M : Matroid α) (n : ℕ) : Prop :=
  ∀ S ⊆ M.E, S.encard < ↑n → M.Indep S

/-- The same placement of the given rows works for every last basis. -/
def Universal (M : Matroid α) (B : ι → Set α) (n : ℕ) : Prop :=
  ∃ A : ι → Fin n → α, (∀ i, BijOn (A i) univ (B i)) ∧
    ∀ Y, M.IsBase Y → ∃ y : Fin n → α, BijOn y univ Y ∧
      ∀ j, M.IsBase (insert (y j) (column A j))

lemma Ready.balanced [Finite α] (h : Ready R A) (S : Set α) :
    R S ≤ ∑ j, R.over (column A j) S := by
  let J := {j | S ⊆ hyper R A j}
  have hh := h J S (fun _ hj ↦ hj)
  have hf : n ≤ (∑ j, R.over (column A j) S) + J.ncard := by
    rw [count J,← Finset.sum_add_distrib]
    have he (j : Fin n) : 1 ≤ R.over (column A j) S + (if j ∈ J then 1 else 0) := by
      split
      · omega
      rename_i hn
      have ht : R.over (column A j) S ≠ 0 := fun h ↦ hn (R.over_zero_iff.mp h)
      omega
    simpa using Finset.sum_le_sum (s:=Finset.univ) fun j _ ↦ he j
  omega

lemma ground_profiles (hr : M.eRank = ↑n) (hu : U.Finite) (hg : U ⊆ M.E) :
    ∃ V : Set α, V.Finite ∧ U ⊆ V ∧ V ⊆ M.E ∧ M.eRk V = M.eRank ∧
      ∀ S : Set α, ∃ J ⊆ V, ∀ C ⊆ U, M.eRk (C ∪ J) = M.eRk (C ∪ S) := by
  obtain ⟨V,hv,hs,hprof⟩ := finite_profiles hr hu
  have hp (S : Set α) : ∃ J ⊆ V ∩ M.E,
      ∀ C ⊆ U, M.eRk (C ∪ J) = M.eRk (C ∪ S) := by
    obtain ⟨J,hj,hc⟩ := hprof S
    refine ⟨J ∩ M.E,inter_subset_inter_left _ hj,?_⟩
    intro C hC
    rw [← hc C hC,← M.eRk_inter_ground (C ∪ J),union_inter_distrib_right,
      inter_eq_left.mpr (hC.trans hg)]
  refine ⟨V ∩ M.E,hv.inter_of_left _,subset_inter hs hg,inter_subset_right,?_,hp⟩
  obtain ⟨J,hj,hc⟩ := hp M.E
  have he := hc ∅ (empty_subset _)
  rw [empty_union,empty_union,← Matroid.eRank_def] at he
  exact (M.eRk_le_eRank _).antisymm (he.ge.trans (M.eRk_mono hj))

lemma column_image {β : Type*} (f : α → β) (A : ι → Fin n → α) (j : Fin n) :
    column (fun i ↦ f ∘ A i) j = f '' column A j := by
  rw [column,column,← range_comp]
  rfl

variable [Fintype ι]

theorem finite_lift_with (P : (ι → Fin n → α) → Prop)
    (hr : M.eRank = ↑n) (hp : Paving M n)
    (hrows : Fintype.card ι + 1 = n) (hb : ∀ i, M.IsBase (B i))
    (solve : ∀ (V : Set α) [Fintype V], V ⊆ M.E → (∀ i, B i ⊆ V) →
      Input (Rank.supported M V) (fun i ↦ Subtype.val ⁻¹' B i) n →
      ∃ A : ι → Fin n → V, Proper (fun i ↦ Subtype.val ⁻¹' B i) A ∧
        Ready (Rank.supported M V) A ∧ P (fun i ↦ Subtype.val ∘ A i)) :
    ∃ A : ι → Fin n → α, (∀ i, BijOn (A i) univ (B i)) ∧ P A ∧ LastBalanced M (column A) := by
  let U := ⋃ i, B i
  have hu : U.Finite := by
    apply finite_iUnion
    intro i
    rw [← encard_lt_top_iff,(hb i).encard_eq_eRank,hr]
    exact ENat.coe_lt_top _
  have hg : U ⊆ M.E := iUnion_subset fun i ↦ (hb i).subset_ground
  obtain ⟨V,hv,hs,hg',ht,hprof⟩ := ground_profiles hr hu hg
  letI : Fintype V := hv.fintype
  let e : V → α := Subtype.val
  let R := Rank.supported M V
  let C := fun i ↦ e ⁻¹' B i
  have hB (i : ι) : B i ⊆ V := (subset_iUnion B i).trans hs
  have he (i : ι) : e '' C i = B i :=
    image_preimage_eq_of_subset (by rw [show range e = V from Subtype.range_val]; exact hB i)
  have hi : Injective e := Subtype.val_injective
  have hbij (i : ι) : BijOn e (C i) (B i) :=
    he i ▸ (hi.injOn (s:=C i)).bijOn_image
  have X : Input R C n := by
    refine ⟨ENat.coe_inj.mp ((Rank.supported_univ ht).trans hr),hrows,?_,?_⟩
    · intro S hc
      have hh : e '' S ⊆ M.E := by rintro _ ⟨x,_,rfl⟩; exact hg' x.property
      have hk : (e '' S).encard = S.ncard := by
        rw [← ((Set.toFinite _).image _).cast_ncard_eq,ncard_image_of_injective S hi]
      apply ENat.coe_inj.mp
      rw [show ((R S : ℕ) : ℕ∞) = M.eRk (e '' S) from Rank.supported_cast _ _,
        (hp _ hh (by rw [hk]; exact ENat.coe_lt_coe.mpr hc)).eRk_eq_encard,hk]
    intro i
    apply (Rank.supported_base ht _).mpr
    change M.IsBase (e '' C i)
    rw [he]
    exact hb i
  obtain ⟨A,hA,h,hP⟩ := solve V hg' hB X
  refine ⟨fun i ↦ e ∘ A i, fun i ↦ (hbij i).comp (hA.row i),hP,?_,?_⟩
  · intro j
    rw [column_image]
    have hf := (Set.toFinite (column A j)).image e
    refine ⟨(Matroid.indep_iff_eRk_eq_encard_of_finite hf).mpr ?_,?_⟩
    · rw [← hf.cast_ncard_eq,ncard_image_of_injective _ hi,
        ← show ((R (column A j) : ℕ) : ℕ∞) = M.eRk (e '' column A j) from
          Rank.supported_cast _ _]
      have := X.card_col hA j
      exact congrArg Nat.cast (X.paving _ (by omega))
    rw [ncard_image_of_injective _ hi]
    exact X.card_col hA j
  have hd (j : Fin n) : Subtype.val '' column A j ⊆ U := by
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact mem_iUnion.mpr ⟨i,hA.mem i j⟩
  simp_rw [column_image]
  exact profiles_sum hprof hd h.balanced

theorem finite_lift (hr : M.eRank = ↑n) (hp : Paving M n)
    (hrows : Fintype.card ι + 1 = n) (hb : ∀ i, M.IsBase (B i))
    (solve : ∀ (V : Set α) [Fintype V], V ⊆ M.E → (∀ i, B i ⊆ V) →
      Input (Rank.supported M V) (fun i ↦ Subtype.val ⁻¹' B i) n →
      ∃ A : ι → Fin n → V, Proper (fun i ↦ Subtype.val ⁻¹' B i) A ∧
        Ready (Rank.supported M V) A) :
    ∃ A : ι → Fin n → α, (∀ i, BijOn (A i) univ (B i)) ∧ LastBalanced M (column A) := by
  obtain ⟨A,hA,_,h⟩ := finite_lift_with (fun _ ↦ True) hr hp hrows hb
    (fun V _ hg hv X ↦ by
      obtain ⟨A,hA,h⟩ := solve V hg hv X
      exact ⟨A,hA,h,trivial⟩)
  exact ⟨A,hA,h⟩

theorem lift (hr : M.eRank = ↑n) (hp : Paving M n)
    (hrows : Fintype.card ι + 1 = n) (hb : ∀ i, M.IsBase (B i))
    (solve : ∀ (V : Set α) [Fintype V], V ⊆ M.E → (∀ i, B i ⊆ V) →
      Input (Rank.supported M V) (fun i ↦ Subtype.val ⁻¹' B i) n →
      ∃ A : ι → Fin n → V, Proper (fun i ↦ Subtype.val ⁻¹' B i) A ∧
        Ready (Rank.supported M V) A) :
    Universal M B n := by
  obtain ⟨A,hA,h⟩ := finite_lift hr hp hrows hb solve
  exact ⟨A,hA,fun _ ↦ h.complete hr⟩

end Rota.Delta.Pave
