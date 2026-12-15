import Arithmetic.Bases.Prefix.DeltaSparse

/-! For the full-support case, choose two consecutive pairs by taking
    an independent pair in one projection and a partner of the remaining
    element in the next projection. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α : Type*} [Finite α] {R : Rank α} {B A P : Set α}
  {x y z a b c d : α}

namespace Rank

/-- Choose an independent pair and a distinct third label. -/
lemma three_labels (K : Rank α) (hc : P.ncard = 3) (hr : K P = 2) :
    ∃ x ∈ P, ∃ y ∈ P, ∃ z ∈ P, x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ K {x,y} = 2 := by
  obtain ⟨x,hx,y,hy,hxy⟩ := K.rank_two_iff.mp hr.ge
  have hne := K.ind_pair_ne hxy
  have hh := ncard_diff_add_ncard_of_subset (pair_subset_iff.mpr ⟨hx,hy⟩)
  rw [ncard_pair hne,hc] at hh
  obtain ⟨z,hz⟩ := ncard_eq_one.mp (show (P \ {x,y}).ncard = 1 by omega)
  obtain ⟨hz,hz'⟩ := hz.symm.subset (mem_singleton _)
  exact ⟨x,hx,y,hy,z,hz,hne,fun h ↦ hz' (Or.inl h),fun h ↦ hz' (Or.inr h),hxy⟩

lemma select_last (hB : R.Base B) (ha : A ⊆ B)
    (hp : (R.over (B \ A)).Base P) (hc : A.ncard = 3)
    (ha' : a ∈ A) (hd : d ∈ B) :
    ∃ b c, A \ {a} = {b,c} ∧ b ≠ c ∧
      (d ∈ (R.res P B).live → R.over (B \ {c,d}) P = 2) := by
  have hh := ncard_diff_singleton_add_one ha'
  obtain ⟨b,c,hbc,h⟩ := ncard_eq_two.mp (show (A \ {a}).ncard = 2 by omega)
  have hs : {b,c} ⊆ A := h.symm.subset.trans diff_subset
  have hb := ha (hs (mem_insert _ _))
  have hc' := ha (hs (mem_insert_of_mem _ (mem_singleton _)))
  have hbc' : R.res P B {b,c} = 2 := by
    rw [projection hB _ (hs.trans ha),projection_basis hB ha hp hs,ncard_pair hbc]
  by_cases he : d ∈ (R.res P B).live
  · rcases (R.res P B).pair_choice hbc' he with h₁ | h₁
    · rw [projection hB _ (pair_subset_iff.mpr ⟨hb,hd⟩)] at h₁
      exact ⟨c,b,h.trans (pair_comm _ _),hbc.symm,fun _ ↦ h₁⟩
    · rw [projection hB _ (pair_subset_iff.mpr ⟨hc',hd⟩)] at h₁
      exact ⟨b,c,h,hbc,fun _ ↦ h₁⟩
  exact ⟨b,c,h,hbc,fun hh ↦ (he hh).elim⟩

lemma path_labels (hB : R.Base B) (hd : d ∈ B) (hp : P.ncard = 3)
    (hcb : ∀ x ∈ P, R.Hits B x c)
    (h₁ : R.over (B \ {b,c}) P = 2)
    (h₂ : d ∈ (R.res P B).live → R.over (B \ {c,d}) P = 2) :
    ∃ x ∈ P, ∃ y ∈ P, ∃ z ∈ P, x ≠ y ∧ z ≠ x ∧ z ≠ y ∧
      R.Clear B x y b c ∧ R.Clear B y z c d := by
  obtain ⟨x,hx,y,hy,z,hz,hxy,hzx,hzy,he⟩ := (R.over _).three_labels hp h₁
  have hxyc : R.Clear B x y b c := fun h ↦ (by have := h.2.2.2.2; omega)
  by_cases h : R.Clear B y z c d
  · exact ⟨x,hx,y,hy,z,hz,hxy,hzx,hzy,hxyc,h⟩
  obtain ⟨_,hyd,_,_,hyz⟩ := not_not.mp h
  have hact : d ∈ (R.res P B).live := by
    have hd' := singleton_subset_iff.mpr hd
    have hm := (R.over (B \ {d})).mono (singleton_subset_iff.mpr hy)
    rw [(R.hits_iff _ _ _).mp hyd,← projection hB _ hd'] at hm
    exact hm.antisymm' ((R.res P B).singleton d)
  have hr := h₂ hact
  have hzl : z ∈ (R.over (B \ {c,d})).live := (hcb z hz).live (mem_insert _ _)
  obtain ⟨w,hw,hwz⟩ := (R.over _).exists_partner hzl hr.ge
  rw [pair_comm z w] at hwz
  have hzx' : z ≠ w := ((R.over _).ind_pair_ne hwz).symm
  have hwx : w = x := by
    by_contra hwx
    have hwy : w ≠ y := fun h ↦ by rw [h] at hwz; omega
    have hsub : {x,y,z} ⊆ P := insert_subset_iff.mpr ⟨hx,pair_subset_iff.mpr ⟨hy,hz⟩⟩
    have hc : ({x,y,z} : Set α).ncard = 3 :=
      ncard_eq_three.mpr ⟨x,y,z,hxy,hzx.symm,hzy.symm,rfl⟩
    have hh := (eq_of_subset_of_ncard_le hsub (by omega)).symm.subset hw
    simp [hwx,hwy,hzx'.symm] at hh
  subst w
  rw [pair_comm x y] at he
  exact ⟨y,hy,x,hx,z,hz,hxy.symm,hzy,hzx,
    fun h ↦ (by have := h.2.2.2.2; omega),fun h ↦ (by have := h.2.2.2.2; omega)⟩

lemma first_dense (hB : R.Base B) (ha : A ⊆ B)
    (hp : (R.over (B \ A)).Base P) (hn : A.ncard = 3)
    (h : ∀ x ∈ P, ∀ i ∈ A, R.Hits B x i) :
    ∃ a, First R B A P a := by
  obtain ⟨a,ha'⟩ := (ncard_pos).mp (show 0 < A.ncard by omega)
  letI : Nonempty α := ⟨a⟩
  obtain ⟨g,hg⟩ := match_block hB ha hp
  have hc : P.ncard = 3 := by rw [← hg.1.image_eq,ncard_image_of_injOn hg.1.injOn,hn]
  refine ⟨a,ha',?_⟩
  intro d hd
  obtain ⟨b,c,hbc,hne,h₂⟩ := select_last hB ha hp hn ha' hd
  have hb := hbc.symm.subset (mem_insert _ _)
  have hc' := hbc.symm.subset (mem_insert_of_mem _ (mem_singleton _))
  have hab : b ≠ a := hb.2
  have h₁ := projection_basis hB ha hp (pair_subset_iff.mpr ⟨hb.1,hc'.1⟩)
  rw [ncard_pair hne] at h₁
  obtain ⟨x,hx,y,hy,z,hz,hxy,hzx,hzy,h₁',h₂'⟩ :=
    path_labels hB hd hc (fun x hx ↦ h x hx c hc'.1) h₁ h₂
  obtain ⟨f,hf,hfa,hfb⟩ := order_two hg.1 ha' hb.1 hab.symm hx hy hxy
  have hfc : f c = z := by
    obtain ⟨i,hi,hi'⟩ := hf.surjOn hz
    have hia : i ≠ a := fun he ↦ hzx (hi'.symm.trans ((congrArg f he).trans hfa))
    have hib : i ≠ b := fun he ↦ hzy (hi'.symm.trans ((congrArg f he).trans hfb))
    have hic := hbc.subset (show i ∈ A \ {a} from ⟨hi,hia⟩)
    have hci : i = c := mem_singleton_iff.mp ((mem_insert_iff.mp hic).resolve_left hib)
    exact hci ▸ hi'
  refine ⟨f,b,c,⟨hf,fun i hi ↦ h _ (hf.mapsTo hi) _ hi⟩,hbc,hne,?_,?_⟩
  · rwa [Good,hfa,hfb]
  · rwa [Good,hfb,hfc]

/-- A size-three block has a leading coordinate that can be fixed before
    choosing the orientation of the adjoining pair. -/
theorem first_exists (hB : R.Base B) (ha : A ⊆ B)
    (hp : (R.over (B \ A)).Base P) (hn : A.ncard = 3) :
    ∃ a, First R B A P a := by
  by_cases h : ∀ x ∈ P, ∀ i ∈ A, R.Hits B x i
  · exact first_dense hB ha hp hn h
  push_neg at h
  obtain ⟨x,hx,i,hi,hxi⟩ := h
  exact first_sparse hB ha hp hn hx hi hxi

end Rank
end Rota.Delta
