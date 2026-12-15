import Arithmetic.Bases.RepeatedPoints.RotaFullPrune

/-! Which ordinary occurrences remain in a pool, including
a frequency bound on its unmarked heavy points. -/
noncomputable section
open scoped Classical
namespace Rota.Full.Pruning.Zone
open Set Girth
variable {β ι : Type*} [Fintype β] [Fintype ι]
  {n d L h k m : ℕ} {Z : Zone β ι n d L h k m} {F : Fin L → Set β}
  {D : ι → Set β} {r : Fin L} {i : ι} {G : Set β}

lemma mem_pool (hi : i ∈ Z.A F D r) {p : β} :
    p ∈ Z.T F D r i ↔
      p ∈ Z.B i ∧ p ∈ F r ∧ p ∉ ultra Z.B n L ∧ p ∉ Z.W F ∧ p ∉ D i := by
  simp only [T,pool,if_pos hi,mem_diff,mem_inter_iff,mem_union]
  tauto

lemma pool_in (Z : Zone β ι n d L h k m) (F : Fin L → Set β) (D : ι → Set β)
    (r : Fin L) (i : ι) : Z.T F D r i ⊆ F r := by
  by_cases hi : i ∈ Z.A F D r
  · exact fun _ hp => ((mem_pool hi).mp hp).2.1
  simp [T,pool,hi]

lemma State.pool_cover (s : Z.State F D) (hi : i ∈ Z.A F D r) :
    Z.B i \ ultra Z.B n L ⊆ (Z.T F D r i ∪ Z.W F) ∪ Z.faults F D r i := by
  rintro p ⟨hp,hu⟩
  by_cases hw : p ∈ Z.W F
  · exact .inl (.inr hw)
  by_cases he : p ∉ F r ∨ p ∈ D i
  · refine .inr ⟨hp,?_,he⟩
    intro hh
    apply hw
    rcases he with he|he
    · exact ⟨hh,r,he⟩
    exact s.reserved i ⟨he,hh⟩
  push_neg at he
  exact .inl (.inl ((mem_pool hi).mpr ⟨hp,he.1,hu,hw,he.2⟩))

lemma State.eligible (s : Z.State F D) (hi : i ∈ Z.A F D r) :
    n ≤ 10^122 * (Z.T F D r i).ncard := by
  have hs := (ncard_le_ncard (s.pool_cover hi)).trans (ncard_union_le _ _)
  have hh := ncard_union_le (Z.T F D r i) (Z.W F)
  exact room Z.par s.marks (Z.par.far_row Z.input i)
    (hs.trans (Nat.add_le_add hh hi.2.le))

lemma State.heavy_freq (s : Z.State F D) {p : β} (hh : p ∈ heavy Z.B n k)
    (hu : p ∉ ultra Z.B n L) (hw : p ∉ Z.W F) (r : Fin L) :
    price n k ≤ freq (Z.T F D r) p := by
  have hf := cutoff Z.par (show n ≤ k^2 * freq Z.B p from hh)
    (Z.groups.many p hh r) (s.few r)
  have hs : {i ∈ Z.active r | p ∈ Z.B i} ⊆
      {i | p ∈ Z.T F D r i} ∪ (Z.active r \ Z.A F D r) := by
    rintro i ⟨ha,hi⟩
    by_cases hb : i ∈ Z.A F D r
    · refine .inl ((mem_pool hb).mpr ⟨hi,?_,hu,hw,?_⟩)
      · exact Classical.byContradiction fun hn => hw ⟨hh,r,hn⟩
      exact fun h => hw (s.reserved i ⟨h,hh⟩)
    exact .inr ⟨ha,hb⟩
  exact Nat.le_of_add_le_add_right
    (hf.trans ((ncard_le_ncard hs).trans (ncard_union_le _ _)))

lemma count_loss (T : ι → Set β) (G : Set β) :
    loss T G = ∑ p ∈ (Gᶜ).toFinset, freq T p := by
  simp only [loss,freq,card_sum_univ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [ncard_eq_toFinset_card']
  congr 1
  ext
  simp [and_comm]

lemma State.mark_incr (s : Z.State F D) (r : Fin L) (G : Set β) :
    price n k * (Z.W (Function.update F r G)).ncard ≤
      price n k * (Z.W F).ncard + (loss (Z.T F D r) G + n*(Z.U F \ G).ncard) := by
  let H := ((heavy Z.B n k \ ultra Z.B n L) \ Z.W F) \ G
  have hH : H ⊆ Gᶜ := fun _ hp => hp.2
  have hl : price n k * H.ncard ≤ loss (Z.T F D r) G := by
    rw [count_loss]
    calc
      _ = ∑ _ ∈ H.toFinset, price n k := by simp [ncard_eq_toFinset_card',mul_comm]
      _ ≤ ∑ p ∈ H.toFinset, freq (Z.T F D r) p := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨⟨⟨hh,hu⟩,hw⟩,_⟩ := mem_toFinset.mp hp
        exact s.heavy_freq hh hu hw _
      _ ≤ _ := Finset.sum_le_sum_of_subset (fun p hp => mem_toFinset.mpr (hH (mem_toFinset.mp hp)))
  have hs : Z.W (Function.update F r G) ⊆ Z.W F ∪ (H ∪ (Z.U F \ G)) := by
    rintro p ⟨hh,r',hr'⟩
    by_cases hw : p ∈ Z.W F
    · exact .inl hw
    have he : p ∉ G := by
      by_cases h : r' = r
      · subst r'; simpa using hr'
      exact (hw ⟨hh,r',by simpa [h] using hr'⟩).elim
    by_cases hu : p ∈ ultra Z.B n L
    · exact .inr (.inr ⟨⟨hu,hw⟩,he⟩)
    exact .inr (.inl ⟨⟨⟨hh,hu⟩,hw⟩,he⟩)
  have hc := (ncard_le_ncard hs).trans ((ncard_union_le _ _).trans
    (Nat.add_le_add_left (ncard_union_le _ _) _))
  apply (Nat.mul_le_mul_left (price n k) hc).trans
  rw [mul_add,mul_add]
  exact Nat.add_le_add_left (Nat.add_le_add hl (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))) _

end Rota.Full.Pruning.Zone
