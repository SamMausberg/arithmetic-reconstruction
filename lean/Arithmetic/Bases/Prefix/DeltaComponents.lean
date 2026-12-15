import Arithmetic.Bases.Prefix.DeltaPartition

/-! Completion when the prescribed permutation has several cycles.
    Split along any nonempty proper invariant subset, solve the two
    complementary contractions, and join their assignments. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α : Type*} [Finite α] {R : Rank α} {B X Y U V P Q T W : Set α}
  {σ x y z w : α → α} {i a b : α}

lemma invariant_split (hp : BijOn σ B B) (hs : U ⊆ B) (hm : MapsTo σ U U) :
    BijOn σ U U ∧ BijOn σ (B \ U) (B \ U) := by
  have hu := bijOn_of_inj rfl hm (hp.injOn.mono hs)
  refine ⟨hu,bijOn_of_inj rfl ?_ (hp.injOn.mono diff_subset)⟩
  rintro i ⟨hi,hi'⟩
  refine ⟨hp.mapsTo hi,?_⟩
  intro hh
  obtain ⟨j,hj,h⟩ := hu.surjOn hh
  exact hi' ((hp.injOn (hs hj) hi h) ▸ hj)

omit [Finite α] in
lemma join_bijOn (hd : Disjoint U V) (he : Disjoint P Q)
    (hx : BijOn x U P) (hy : BijOn y V Q) :
    ∃ f, BijOn f (U ∪ V) (P ∪ Q) ∧ (∀ i ∈ U, f i = x i) ∧ (∀ i ∈ V, f i = y i) := by
  classical
  let f (i : α) := if i ∈ U then x i else y i
  have hu : ∀ i ∈ U, f i = x i := fun _ hi ↦ if_pos hi
  have hv : ∀ i ∈ V, f i = y i := fun _ hi ↦ if_neg (disjoint_right.mp hd hi)
  refine ⟨f,⟨?_,?_,?_⟩,hu,hv⟩
  · rintro i (hi | hi)
    · rw [hu _ hi]; exact Or.inl (hx.mapsTo hi)
    · rw [hv _ hi]; exact Or.inr (hy.mapsTo hi)
  · rintro i (hi | hi) j (hj | hj) h
    · rw [hu _ hi,hu _ hj] at h
      exact hx.injOn hi hj h
    · rw [hu _ hi,hv _ hj] at h
      exact (disjoint_left.mp he (hx.mapsTo hi) (h ▸ hy.mapsTo hj)).elim
    · rw [hv _ hi,hu _ hj] at h
      exact (disjoint_left.mp he (hx.mapsTo hj) (h ▸ hy.mapsTo hi)).elim
    · rw [hv _ hi,hv _ hj] at h
      exact hy.injOn hi hj h
  · rintro i (hi | hi)
    · obtain ⟨j,hj,rfl⟩ := hx.surjOn hi
      exact ⟨j,Or.inl hj,hu _ hj⟩
    · obtain ⟨j,hj,rfl⟩ := hy.surjOn hi
      exact ⟨j,Or.inr hj,hv _ hj⟩

omit [Finite α] in
lemma restore_cut (h : U ∪ V = B) (hd : Disjoint U V) (hi : i ∈ U) (hj : σ i ∈ U)
    (hc : R.over V (cut U σ i ∪ {a,b}) = R.over V univ) :
    R (cut B σ i ∪ {a,b}) = R univ := by
  have hs : V ⊆ cut B σ i := by
    intro k hk
    refine ⟨h.subset (Or.inr hk),?_⟩
    rintro (hki | hkj)
    · exact disjoint_left.mp hd hi (hki ▸ hk)
    · exact disjoint_left.mp hd hj ((mem_singleton_iff.mp hkj) ▸ hk)
  have hu : cut U σ i ⊆ cut B σ i := fun k hk ↦ ⟨h.subset (Or.inl hk.1),hk.2⟩
  have hh := R.mono (union_subset (hs.trans subset_union_left) (union_subset_union_left {a,b} hu))
  have h₁ := R.over_add V (cut U σ i ∪ {a,b})
  have h₂ := R.over_univ V
  exact (R.max _).antisymm (by omega)

omit [Finite α] in
lemma Finish.join (h : U ∪ V = B) (hd : Disjoint U V)
    (hu : BijOn σ U U) (hv : BijOn σ V V)
    (hx : P ∪ Q = X) (hx' : Disjoint P Q) (hy : T ∪ W = Y) (hy' : Disjoint T W)
    (h₁ : Finish (R.over V) U σ P T) (h₂ : Finish (R.over U) V σ Q W) :
    Finish R B σ X Y := by
  obtain ⟨x,y,hxp,hyt,hc⟩ := h₁
  obtain ⟨z,w,hzq,hww,hc'⟩ := h₂
  obtain ⟨f,hf,hfu,hfv⟩ := join_bijOn hd hx' hxp hzq
  obtain ⟨g,hg,hgu,hgv⟩ := join_bijOn hd hy' hyt hww
  rw [h,hx] at hf
  rw [h,hy] at hg
  refine ⟨f,g,hf,hg,?_⟩
  intro i hi
  rcases h.symm.subset hi with hi | hi
  · rw [hfu i hi,hgu i hi]
    exact restore_cut h hd hi (hu.mapsTo hi) (hc i hi)
  · rw [hfv i hi,hgv i hi]
    exact restore_cut ((union_comm _ _).trans h) hd.symm hi (hv.mapsTo hi) (hc' i hi)

/-- Completion for an arbitrary fixed-point-free permutation. -/
theorem finish_perm {R : Rank α} {B X Y : Set α}
    (hB : R.Base B) (hX : R.Base X) (hY : R.Base Y)
    (hp : BijOn σ B B) (hm : ∀ i ∈ B, σ i ≠ i) : Finish R B σ X Y := by
  by_cases ho : ∀ I ⊂ B, I.Nonempty → ∃ i ∈ I, σ i ∉ I
  · exact (Orbit.mk hB hp hm ho).complete hX hY
  push_neg at ho
  obtain ⟨U,hus,hu,hui⟩ := ho
  let V := B \ U
  have h : U ∪ V = B := union_diff_cancel hus.1
  have hd : Disjoint U V := disjoint_sdiff_right
  have hvs : V ⊂ B := by
    refine ⟨diff_subset,?_⟩
    intro he
    obtain ⟨i,hi⟩ := hu
    exact (he (hus.1 hi)).2 hi
  obtain ⟨hu',hv'⟩ := invariant_split hp hus.1 (show MapsTo σ U U from hui)
  obtain ⟨P,Q,hx,hx',hp',hq'⟩ := Rank.partition_exchange hB hX h hd
  obtain ⟨T,W,hy,hy',ht',hw'⟩ := Rank.partition_exchange hB hY h hd
  have h₁ := finish_perm (hB.complement h hd) hp' ht' hu' (fun i hi ↦ hm i (hus.1 hi))
  have h₂ := finish_perm (hB.complement ((union_comm _ _).trans h) hd.symm)
    hq' hw' hv' (fun i hi ↦ hm i (hvs.1 hi))
  exact Finish.join h hd hu' hv' hx hx' hy hy' h₁ h₂
termination_by B.ncard
decreasing_by
  · exact ncard_lt_ncard hus
  · exact ncard_lt_ncard hvs

end Rota.Delta
