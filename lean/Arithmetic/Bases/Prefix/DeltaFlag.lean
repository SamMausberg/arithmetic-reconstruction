import Arithmetic.Bases.Prefix.DeltaSupport

/-! # Rota's basis conjecture along rank-two flags

The ambient matroid is arbitrary and the row bases can overlap. Two rows
are unrestricted. Each other row has to contain a basis of each specified
even-rank set in a common nested sequence. No restrictions are imposed on
which particular basis of a set is contained in such a row.
-/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α ι : Type*} [Finite ι] {h δ : ℕ} {s t : ι}
  {M : Matroid α} {B : ι → Set α} {F : ℕ → Set α}

lemma bijOn_of_range {f : ι → α} {X : Set α}
    (he : range f = X) (hc : X.ncard = Nat.card ι) : BijOn f univ X := by
  subst X
  have hi := (rangeFactorization_surjective (f := f)).bijective_of_nat_card_le
    (by rw [Nat.card_coe_set_eq,hc])
  exact ⟨fun j _ ↦ mem_range_self _,fun _ _ _ _ h ↦ hi.1 (Subtype.ext h),
    fun _ hx ↦ by rw [image_univ]; exact hx⟩

/-- The rank-two flag theorem. The rank is two plus twice the number of
    lower levels, with an optional final singleton. -/
theorem rank_two_flag (hd : δ ≤ 1) (hn : Nat.card ι = 2*(h+1)+δ)
    (hr : M.eRank = ↑(Nat.card ι)) (hst : s ≠ t)
    (hb : ∀ i, M.IsBase (B i)) (hf : Monotone F)
    (hrk : ∀ j ≤ h+1, M.eRk (F j) = ↑(2*j : ℕ))
    (ho : ∀ i, i ≠ s → i ≠ t → ∀ j ≤ h+1, (B i ∩ F j).ncard = 2*j) :
    ∃ A : ι → ι → α, (∀ i, BijOn (A i) univ (B i)) ∧
      ∀ j, M.IsBase (range fun i ↦ A i j) := by
  obtain ⟨U,hU,hu,hB,hF⟩ := finite_support s hr hb F (h+1)
  letI : Finite U := finite_coe_iff.mpr hU
  let f : U → α := Subtype.val
  let R := Rank.supported M U
  let B' (i : ι) := f ⁻¹' B i
  let F' (j : ℕ) := f ⁻¹' F j
  have hR : R univ = Nat.card ι := ENat.coe_inj.mp ((Rank.supported_univ hu).trans hr)
  have fr : Frame R F' h δ := by
    refine ⟨hd,hR.trans hn,fun _ _ h ↦ preimage_mono (hf h),?_⟩
    intro j hj
    apply ENat.coe_inj.mp
    rw [Rank.supported_cast]
    change M.eRk (f '' (f ⁻¹' F j)) = _
    rw [image_preimage_eq_inter_range,show range f = U from Subtype.range_val,hF j hj,hrk j hj]
  have hB' (i : ι) : f '' B' i = B i :=
    image_preimage_eq_of_subset (by rw [show range f = U from Subtype.range_val]; exact hB i)
  have hb' (i : ι) : R.Base (B' i) :=
    (Rank.supported_base hu _).mpr (by change M.IsBase (f '' B' i); rw [hB']; exact hb i)
  have ho' (i : ι) (hi : i ≠ s) (hi' : i ≠ t) (j : ℕ) (hj : j ≤ h+1) :
      (B' i ∩ F' j).ncard = 2*j := by
    rw [← ncard_image_of_injective _ (show Injective f from Subtype.val_injective),
      show F' j = f ⁻¹' F j from rfl,image_inter_preimage,hB',ho i hi hi' j hj]
  obtain ⟨A,hrow,hcol⟩ := Rank.flag fr hR.symm hst hb' ho'
  refine ⟨fun i j ↦ f (A i j),?_,?_⟩
  · intro i
    apply bijOn_of_range
    · rw [range_comp',hrow,hB']
    · rw [← hB',ncard_image_of_injective _ (show Injective f from Subtype.val_injective),
        R.base_ncard (hb' i),hR]
  · intro j
    rw [range_comp' f (fun i ↦ A i j)]
    exact (Rank.supported_base hu _).mp (hcol j)

end Rota.Delta
