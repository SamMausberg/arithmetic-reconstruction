import Arithmetic.Bases.Prefix.DeltaSwitch

/-! Rank five. The full-support case uses one pair exchange. If any
    support is missing, symmetric exchange constructs the desired
    nonconcurrent triangle directly. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α : Type*} [Finite α] {R : Rank α} {B X D : Set α} {x a b c : α}

lemma Last.full_five (hB : R.Base B) (hX : R.Base X) (hc : B.ncard = 5)
    (hf : ∀ x ∈ X, ∀ i ∈ B, R.Hits B x i) : Last R B X := by
  obtain ⟨a,b,c,ha,hb,hc',hab,hac,hbc⟩ := (two_lt_ncard_iff).mp (show 2 < B.ncard by omega)
  let T : Set α := {a,b,c}
  let D := B \ T
  have hs : T ⊆ B := insert_subset_iff.mpr ⟨ha,pair_subset_iff.mpr ⟨hb,hc'⟩⟩
  have ht : T.ncard = 3 := ncard_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩
  have hd : D.ncard = 2 := by
    have hh := ncard_diff_add_ncard_of_subset hs
    unfold D
    omega
  have hu : T ∪ D = B := union_diff_cancel hs
  have hd' : Disjoint T D := disjoint_sdiff_right
  have hT := hB.complement hu hd'
  have hD := hB.complement ((union_comm _ _).trans hu) hd'.symm
  have htri : (R.over D).Tri a b c := hT.2.trans ht
  obtain ⟨Q,P,hv,he,hQ,hP⟩ := Rank.partition_exchange hB hX hu hd'
  have hq : Q.ncard = 3 :=
    ((R.over _).base_ncard hQ).trans (((R.over _).base_ncard hT).symm.trans ht)
  have hp : P.ncard = 2 :=
    ((R.over _).base_ncard hP).trans (((R.over _).base_ncard hD).symm.trans hd)
  have hx (x : α) (hx : x ∈ X) : (R.over D).Interior a b c x :=
    Rank.interior_of_hits htri (fun i hi ↦ (Rank.hits_block hs hi).mpr (hf x hx i (hs hi)))
  obtain ⟨d,hd₀⟩ := (ncard_pos).mp (show 0 < D.ncard by omega)
  by_contra hn
  have hsub : Q ⊆ (R.over D).cl P := by
    intro w hw
    have hl := (hf w (hv.subset (Or.inl hw)) _ hd₀.1).live hd₀
    rw [show B \ D = T from diff_diff_cancel_left hs] at hl
    obtain ⟨u,hu',hP'⟩ := Rank.live_replace hP hl
    have hh := failed_switch hB ht hu hd' hd hv he hP hq hx hw hu' hP' hn
    exact (R.over D).cl_mono (singleton_subset_iff.mpr hu') hh
  have hm := (R.over D).mono hsub
  rw [Rank.cl_rank,hQ.2,hq] at hm
  have := (R.over D).cap P
  omega

lemma Last.sparse_three (hT : R.Base {a,b,c}) (ht : ({a,b,c} : Set α).ncard = 3)
    {y z : α} (hc : ({z,x,y} : Set α).ncard = 3) (hx : R.Hits {a,b,c} x a)
    (hy : R.Hits {a,b,c} y b) (hz : R.Hits {a,b,c} z c) (hm : ¬ R.Hits {a,b,c} x c) :
    Last R {a,b,c} {z,x,y} := by
  have h : R.Tri a b c := hT.2.trans ht
  have he := ((R.base_ncard hT).symm.trans ht)
  have hh : x ∈ R.cl {a,b} := by
    exact R.cl_mono (show ({a,b,c} \ {c} : Set α) ⊆ {a,b} by
      intro w hw; simp at hw ⊢; grind) (not_not.mp hm)
  rw [triple_cycle] at hx
  rw [triple_cycle'] at hy
  exact Last.triangle hT he hc (Rank.sparse_triangle h (Rank.support_side h.rot hx)
    (Rank.support_side h.rot.rot hy) (Rank.support_side h hz) hh)

lemma Last.sparse_five (hB : R.Base B) (hX : R.Base X) (hc : B.ncard = 5)
    (hx : x ∈ X) (hc' : c ∈ B) (hm : ¬ R.Hits B x c) : Last R B X := by
  letI : Nonempty α := ⟨c⟩
  obtain ⟨a,ha,hxa,hX'⟩ := Rank.exchange_at hB hX hx
  have hac : a ≠ c := fun he ↦ hm (he ▸ hxa)
  have hnb : ¬ B ⊆ {a,c} := by
    intro h
    have hh := ncard_le_ncard h
    rw [ncard_pair hac,hc] at hh
    omega
  obtain ⟨b,hb,hb'⟩ := not_subset.mp hnb
  have hab : a ≠ b := fun h ↦ hb' (Or.inl h.symm)
  have hbc : b ≠ c := fun h ↦ hb' (Or.inr h)
  let T : Set α := {a,b,c}
  let D := B \ T
  have hs : T ⊆ B := insert_subset_iff.mpr ⟨ha,pair_subset_iff.mpr ⟨hb,hc'⟩⟩
  have ht : T.ncard = 3 := ncard_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩
  have hd : D.ncard = 2 := by
    have hh := ncard_diff_add_ncard_of_subset hs
    unfold D
    omega
  have hu : T ∪ D = B := union_diff_cancel hs
  have hd' : Disjoint T D := disjoint_sdiff_right
  have hT := hB.complement hu hd'
  have hD := hB.complement ((union_comm _ _).trans hu) hd'.symm
  have h₁ : (R.over {a}).Base (B \ {a}) :=
    hB.complement ((union_comm _ _).trans (union_diff_cancel (singleton_subset_iff.mpr ha)))
      disjoint_sdiff_right.symm
  have h₂ : {b,c} ∪ D = B \ {a} := by
    ext i
    simp [D,T]
    grind
  have h₃ : Disjoint ({b,c} : Set α) D := hd'.mono_left (subset_insert _ _)
  obtain ⟨Q,P,hv,he,hQ,hP⟩ := Rank.partition_exchange h₁ hX' h₂ h₃
  have heq : {a} ∪ D = B \ {b,c} := by ext i; simp [D,T]; grind
  rw [Rank.over_over,heq] at hQ
  rw [Rank.over_over,singleton_union] at hP
  obtain ⟨f,hf⟩ := Rank.match_block hB (pair_subset_iff.mpr ⟨hb,hc'⟩) hQ
  have hy := hf.2 b (mem_insert _ _)
  have hz := hf.2 c (mem_insert_of_mem _ (mem_singleton _))
  have hne : f b ≠ f c := fun h ↦ hbc (hf.1.injOn (mem_insert _ _) (by simp) h)
  have h₄ : insert x Q ∪ P = X := by
    rw [insert_union,hv,insert_diff_singleton,insert_eq_of_mem hx]
  have hs' : Q ∪ P ⊆ X \ {x} := hv.subset
  have hxQ : x ∉ Q := fun h ↦ (hs' (Or.inl h)).2 rfl
  have hxP : x ∉ P := fun h ↦ (hs' (Or.inr h)).2 rfl
  have h₅ : Disjoint (insert x Q) P := by
    exact disjoint_insert_left.mpr ⟨hxP,he⟩
  have hrD := ((R.over _).base_ncard hD).symm.trans hd
  refine Last.join hB hu hd' h₄ h₅ ?_ (Last.pair hrD hd hP)
  have he' : insert x Q = {f c,x,f b} := by
    rw [← hf.1.image_eq,image_pair,triple_cycle']
  have h₆ : (insert x Q).ncard = 3 := by
    rw [ncard_insert_of_notMem hxQ,← ncard_of_bijOn hf.1,ncard_pair hbc]
  rw [he'] at h₆ ⊢
  have haT : a ∈ T := by simp [T]
  have hbT : b ∈ T := by simp [T]
  have hcT : c ∈ T := by simp [T]
  exact Last.sparse_three hT ht h₆ ((Rank.hits_block hs haT).mpr hxa)
    ((Rank.hits_block hs hbT).mpr hy) ((Rank.hits_block hs hcT).mpr hz)
    (fun h ↦ hm ((Rank.hits_block hs hcT).mp h))

theorem Last.five (hB : R.Base B) (hX : R.Base X) (hc : B.ncard = 5) : Last R B X := by
  by_cases hf : ∀ x ∈ X, ∀ i ∈ B, R.Hits B x i
  · exact Last.full_five hB hX hc hf
  push_neg at hf
  obtain ⟨x,hx,c,hc',hm⟩ := hf
  exact Last.sparse_five hB hX hc hx hc' hm

end Rota.Delta
