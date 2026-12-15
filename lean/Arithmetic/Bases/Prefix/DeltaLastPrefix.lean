import Arithmetic.Bases.Prefix.DeltaLastSupport

/-!
# A prefix that completes with every possible last basis

The ordinary rows have a common basis B, and the penultimate basis X is
arbitrary. All columns of those n−1 rows are independent and their
rank-one contractions have combined rank at least that of the ambient
matroid on every set. The argument allows an infinite ambient ground set.
-/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α β : Type*} {M : Matroid α} {B X : Set α} {n : ℕ}

/-- The columns of the prefix are independent and their contracted ranks
    sum to at least the original rank on each set. -/
def LastBalanced (M : Matroid α) (C : Fin n → Set α) : Prop :=
  (∀ i, M.Indep (C i) ∧ (C i).ncard + 1 = n) ∧
    ∀ S, M.eRk S + ∑ i, M.eRk (C i) ≤ ∑ i, M.eRk (C i ∪ S)

lemma last_image (P : Fin (n-2) → Fin n → α) (x : Fin n → α) (e : α → β) (i : Fin n) :
    lastSet (fun r ↦ e ∘ P r) (e ∘ x) i = e '' lastSet P x i := by
  rw [lastSet,lastSet,image_insert_eq,← range_comp]
  rfl

lemma last_size (P : Fin (n-2) → Fin n → α) (x : Fin n → α) (i : Fin n) :
    (lastSet P x i).ncard ≤ n-2+1 := by
  apply (ncard_insert_le _ _).trans
  apply Nat.add_le_add_right
  rw [← image_univ]
  exact (ncard_image_le (s := (univ : Set (Fin (n-2)))) (f := fun r ↦ P r i)).trans_eq ((ncard_univ _).trans (Nat.card_fin _))

lemma last_finite (P : Fin (n-2) → Fin n → α) (x : Fin n → α) (i : Fin n) :
    (lastSet P x i).Finite := (finite_range _).insert _

lemma last_indep (P : Fin (n-2) → Fin n → α) (x : Fin n → α) (i : Fin n)
    (hn : 2 ≤ n) (hr : M.eRk (lastSet P x i) + 1 = ↑n) :
    M.Indep (lastSet P x i) ∧ (lastSet P x i).ncard + 1 = n := by
  have hf := last_finite P x i
  have hu := last_size P x i
  have hl := add_le_add_right (M.eRk_le_encard (lastSet P x i)) 1
  rw [hr,← hf.cast_ncard_eq,← Nat.cast_succ,ENat.coe_le_coe] at hl
  have hc : (lastSet P x i).ncard + 1 = n := by omega
  refine ⟨(Matroid.indep_iff_eRk_eq_encard_of_finite hf).mpr ?_,hc⟩
  rw [← hf.cast_ncard_eq]
  rw [← show ((lastSet P x i).ncard : ℕ∞) + 1 = ↑n by rw [← Nat.cast_succ,Nat.succ_eq_add_one,hc]] at hr
  exact ENat.add_left_injective_of_ne_top (by simp) hr

/-- For a fixed ambient matroid, arrange the ordinary rows and the
    penultimate row before seeing the final basis. -/
theorem universal_last (hr : M.eRank = ↑n) (hn : n = 2 ∨ 4 ≤ n)
    (hB : M.IsBase B) (hX : M.IsBase X) :
    ∃ (P : Fin (n-2) → Fin n → α) (x : Fin n → α),
      (∀ r, BijOn (P r) univ B) ∧ BijOn x univ X ∧ LastBalanced M (lastSet P x) := by
  have hf {A : Set α} (hA : M.IsBase A) : A.Finite := by
    rw [← encard_lt_top_iff,hA.encard_eq_eRank,hr]
    exact ENat.coe_lt_top _
  obtain ⟨V,hv,hs,hprof⟩ := finite_profiles hr ((hf hB).union (hf hX))
  letI : Finite V := finite_coe_iff.mpr hv
  have hb : B ⊆ V := subset_union_left.trans hs
  have hx : X ⊆ V := subset_union_right.trans hs
  have hu : M.eRk V = M.eRank :=
    (M.eRk_le_eRank _).antisymm (hB.eRk_eq_eRank.ge.trans (M.eRk_mono hb))
  let e : V → α := Subtype.val
  let R := Rank.supported M V
  have he {A : Set α} (ha : A ⊆ V) : e '' (e ⁻¹' A) = A :=
    image_preimage_eq_of_subset (by rw [show range e = V from Subtype.range_val]; exact ha)
  have hbij {A : Set α} (ha : A ⊆ V) : BijOn e (e ⁻¹' A) A := by
    have hh := (show Injective e from Subtype.val_injective).injOn (s := e ⁻¹' A)
    have hh' := hh.bijOn_image
    rwa [he ha] at hh'
  have hbase {A : Set α} (ha : A ⊆ V) (hA : M.IsBase A) : R.Base (e ⁻¹' A) :=
    (Rank.supported_base hu _).mpr (by change M.IsBase (e '' (e ⁻¹' A)); rw [he ha]; exact hA)
  have ht : R univ = n := ENat.coe_inj.mp ((Rank.supported_univ hu).trans hr)
  obtain ⟨P,x,hp,hx',hc,h⟩ := last_array (hbase hb hB) (hbase hx hX) ht hn
  refine ⟨fun r ↦ e ∘ P r,e ∘ x,fun r ↦ (hbij hb).comp (hp r),(hbij hx).comp hx',?_,?_⟩
  · intro i
    apply last_indep _ _ _ (by omega)
    rw [last_image,← Rank.supported_cast,← Nat.cast_succ]
    exact congrArg Nat.cast (hc i)
  have hd (i : Fin n) : Subtype.val '' lastSet P x i ⊆ B ∪ X := by
    rw [lastSet,image_insert_eq]
    refine insert_subset_iff.mpr ⟨Or.inr (hx'.mapsTo (mem_univ _)),?_⟩
    rintro _ ⟨_,⟨r,rfl⟩,rfl⟩
    exact Or.inl ((hp r).mapsTo (mem_univ _))
  simp_rw [last_image]
  exact profiles_sum hprof hd h

end Rota.Delta
