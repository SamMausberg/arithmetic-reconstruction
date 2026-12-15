import Arithmetic.Bases.Layers.DeltaLayerTrack

/-! Alternating paths keep all layer counts and exchange designated omissions. -/
noncomputable section
open scoped Classical
open Set Function Rota.Delta.Pave Rota.Delta.Omit
namespace Rota.Delta.Layer

variable {α γ ι : Type*} {n : ℕ} {B : ι → Set α} {A A' : ι → Fin n → α}
    {j l k : Fin n} {i : ι} {D : Set ι} {u : α → γ} {s t : γ}
    {S T F G : Set α} {x y : α}
variable [Fintype γ]

lemma part_card (u : α → γ) (h : S.Finite) :
    ∑ s, (part u S s).ncard = S.ncard := by
  letI : Fintype S := h.fintype
  have ht (s : γ) : (part u S s).ncard = {x : S | u x.val = s}.ncard := by
    refine (card (f:=fun x : S ↦ x.val) ?_).symm
    exact ⟨fun x hx ↦ ⟨x.property,hx⟩,Subtype.val_injective.injOn,
      fun x hx ↦ ⟨⟨x,hx.1⟩,hx.2,rfl⟩⟩
  simp_rw [ht,count,mem_setOf_eq]
  rw [Finset.sum_comm]
  simp [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]

variable [Fintype ι] {W : ι → Fin n → α}

lemma extend_count (ha : Injective (fun i ↦ A i j)) (ha' : Injective (fun i ↦ A' i j))
    (hh : ∀ s ≠ t, (slice u A' s j).ncard = (slice u A s j).ncard) (s : γ) :
    (slice u A' s j).ncard = (slice u A s j).ncard := by
  by_cases hn : s ≠ t
  · exact hh s hn
  have hs := not_ne_iff.mp hn
  subst s
  have h : ∑ s, (slice u A' s j).ncard = ∑ s, (slice u A s j).ncard := by
    rw [show (∑ s, (slice u A' s j).ncard) = (column A' j).ncard from
        part_card u (finite_range _),
      show (∑ s, (slice u A s j).ncard) = (column A j).ncard from part_card u (finite_range _),
      column,column,ncard_range_of_injective ha,ncard_range_of_injective ha']
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t),
    ← Finset.add_sum_erase _ (fun s ↦ (slice u A s j).ncard) (Finset.mem_univ t),
    Finset.sum_congr rfl (fun s hs ↦ hh s (Finset.mem_erase.mp hs).1)] at h
  exact Nat.add_right_cancel h

lemma Match.keep (h : Match u t A W j l) (ha : Proper B A)
    (hj : Exit W j l D S) (hl : Exit W l j D T) (s : γ) :
    (slice u (change A j l D) s j).ncard = (slice u A s j).ncard := by
  have hi := change_inj ha.col (h.symm.transfer hl.1)
  refine extend_count (t:=t) (ha.col _) hi ?_ s
  intro r hn
  rw [(h.modify D).slice_card_eq hi (change_inj h.col hl.1),
     h.toTrack.slice_card_eq (ha.col j) (h.col j),h.invariant hj.1 hn]

omit [Fintype γ] [Fintype ι] in
lemma Match.wanted (h : Match u t A W j l) (hs : S ⊆ slice u A t j)
    (hs' : ¬ S ⊆ slice u A t l) : S ⊆ column W j ∧ ¬ S ⊆ column W l := by
  rw [h.slice_eq j] at hs
  rw [h.slice_eq l] at hs'
  exact ⟨hs.trans part_sub,fun he ↦ hs' fun _ hx ↦ ⟨he hx,(hs hx).2⟩⟩

omit [Fintype γ] [Fintype ι] in
lemma Match.removed (h : Match u t A W j l) (hs : S ⊆ slice u A t j)
    (hd : Exit W j l D S) : (S \ slice u (change A j l D) t j).ncard = 1 := by
  rw [h.slice_eq j] at hs
  rw [(h.modify D).slice_eq j]
  have he : S \ slice u (change W j l D) t j = S \ column (change W j l D) j := by
    exact Subset.antisymm
      (fun _ hz ↦ ⟨hz.1,fun hh ↦ hz.2 ⟨hh,(hs hz.1).2⟩⟩)
      (fun _ hz ↦ ⟨hz.1,fun hh ↦ hz.2 hh.1⟩)
  rw [he,Omit.removed h.col (hs.trans part_sub)]
  exact hd.2

lemma pair (ha : Proper B A) (hq : ∀ s, (slice u A s j).ncard = (slice u A s l).ncard)
    (hs : S ⊆ slice u A t j) (ht : T ⊆ slice u A t l)
    (hs' : ¬ S ⊆ slice u A t l) (ht' : ¬ T ⊆ slice u A t j) :
    ∃ A' : ι → Fin n → α, Proper B A' ∧
      (∀ k s, (slice u A' s k).ncard = (slice u A s k).ncard) ∧
      (S \ slice u A' t j).ncard = 1 ∧ (T \ slice u A' t l).ncard = 1 ∧
      slice u A' t j ∩ slice u A' t l ⊆ slice u A t j ∩ slice u A t l ∧
      ∀ k, k ≠ j → k ≠ l → slice u A' t k = slice u A t k := by
  obtain ⟨W,h⟩ := matched ha (show j ≠ l from fun e ↦ hs' (e ▸ hs)) hq t
  obtain ⟨hj,hj'⟩ := h.wanted hs hs'
  obtain ⟨hl,hl'⟩ := h.symm.wanted ht ht'
  obtain ⟨D,hj,hl⟩ := paths h.col hj hl hj' hl'
  refine ⟨_, change_proper ha (h.transfer hj.1) (h.symm.transfer hl.1),?_,
    h.removed hs hj,by rw [change_symm]; exact h.symm.removed ht hl,?_,?_⟩
  · intro k s
    by_cases hk : k = j
    · subst k
      exact h.keep ha hj hl s
    by_cases hk' : k = l
    · subst k
      rw [change_symm]
      exact h.symm.keep ha hl hj s
    rw [slice,change_out _ _ hk hk']
    rfl
  · rintro x ⟨hx,hy⟩
    have hh := intersection ha.col j l D ⟨hx.1,hy.1⟩
    exact ⟨⟨hh.1,hx.2⟩,⟨hh.2,hy.2⟩⟩
  intro k hk hk'
  rw [slice,change_out _ _ hk hk']
  rfl

end Rota.Delta.Layer
