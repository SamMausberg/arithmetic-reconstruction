import Arithmetic.Bases.RepeatedPoints.RotaFullOptimal

/-! Sets of at most n points miss a large part of each pool. -/
noncomputable section
open scoped Classical
namespace Rota.Full.Pruning.Zone
open Set Girth
variable {β ι : Type*} [Fintype β] [Fintype ι]
  {n d L h k m : ℕ} {Z : Zone β ι n d L h k m} {F : Fin L → Set β}
  {D : ι → Set β} {r : Fin L} {i : ι} {G : Set β}

lemma cross (Z : Zone β ι n d L h k m) (hg : G.ncard ≤ n) (i j : ι) :
    (Z.B i \ Z.B j).ncard ≤ (Z.B i \ G).ncard + (Z.B j \ G).ncard := by
  have hs : Z.B i \ Z.B j ⊆ (Z.B i \ G) ∪ (G \ Z.B j) := by
    intro p hp
    by_cases he : p ∈ G
    · exact .inr ⟨he,hp.2⟩
    exact .inl ⟨hp.1,he⟩
  have h₁ := ncard_inter_add_ncard_diff_eq_ncard G (Z.B j)
  have h₂ := ncard_inter_add_ncard_diff_eq_ncard (Z.B j) G
  rw [inter_comm,Z.input.sizes] at h₂
  exact ((ncard_le_ncard hs).trans (ncard_union_le _ _)).trans
    (Nat.add_le_add_left (by omega) _)

lemma low_raw (Z : Zone β ι n d L h k m) (r : Fin L) (hg : G.ncard ≤ n) :
    m*n ≤ 4*10^120*∑ i ∈ (Z.active r).toFinset, (Z.B i \ G).ncard := by
  have h₀ : 0 < m := by
    have hh := RowSelection.active_lower Z.par
    have := Z.par.npos
    by_contra! h
    rw [show m = 0 from by omega,mul_zero] at hh
    omega
  have hA : (Z.active r).Nonempty := (ncard_pos (toFinite _)).mp
    ((Z.groups.count r).symm ▸ h₀)
  obtain ⟨i,hi,hmin⟩ := minimum hA (fun i => (Z.B i \ G).ncard)
  have hc (j) (hj : j ∈ (Z.active r).toFinset) :
      (Z.B i \ Z.B j).ncard ≤ 2 * (Z.B j \ G).ncard := by
    have := Z.cross hg i j
    have := hmin j (mem_toFinset.mp hj)
    omega
  apply (Z.groups.spread i r).trans
  apply (Nat.mul_le_mul_left _ (Finset.sum_le_sum hc)).trans
  rw [← Finset.mul_sum,← mul_assoc]
  exact le_rfl

def exempt (Z : Zone β ι n d L h k m) (r : Fin L) :=
  {p ∈ ultra Z.B n L | (Z.old p).1 = r}

lemma State.loss_at (s : Z.State F D) (hv : Z.U F \ Z.exempt r ⊆ G)
    (hi : i ∈ Z.A F D r) :
    (Z.B i \ G).ncard ≤ (Z.T F D r i \ G).ncard +
      ((Z.W F).ncard + (Z.exempt r).ncard + price n k) := by
  have hs : Z.B i \ G ⊆ (Z.T F D r i \ G) ∪
      ((Z.W F ∪ Z.exempt r) ∪ Z.faults F D r i) := by
    rintro p ⟨hp,hg⟩
    by_cases hu : p ∈ ultra Z.B n L
    · by_cases hw : p ∈ Z.W F
      · exact .inr (.inl (.inl hw))
      by_cases he : p ∈ Z.exempt r
      · exact .inr (.inl (.inr he))
      exact (hg (hv ⟨⟨hu,hw⟩,he⟩)).elim
    rcases s.pool_cover hi ⟨hp,hu⟩ with (ht|hw)|hh
    · exact .inl ⟨ht,hg⟩
    · exact .inr (.inl (.inl hw))
    exact .inr (.inr hh)
  apply ((ncard_le_ncard hs).trans (ncard_union_le _ _)).trans
  exact Nat.add_le_add_left ((ncard_union_le _ _).trans (Nat.add_le_add (ncard_union_le _ _) hi.2.le)) _

lemma State.loss_total (s : Z.State F D) (hv : Z.U F \ Z.exempt r ⊆ G) :
    ∑ i ∈ (Z.active r).toFinset, (Z.B i \ G).ncard ≤
      loss (Z.T F D r) G + (m*((Z.W F).ncard + (Z.exempt r).ncard + price n k) +
        (Z.active r \ Z.A F D r).ncard*n) := by
  let g (i : ι) := (Z.B i \ G).ncard
  let E := Z.A F D r
  let H := Z.active r \ E
  have hE : E ⊆ Z.active r := fun _ h => h.1
  have hsum : ∑ i ∈ (Z.active r).toFinset, g i = ∑ i ∈ E.toFinset, g i + ∑ i ∈ H.toFinset, g i := by
    have ht : E.toFinset ⊆ (Z.active r).toFinset := fun i hi =>
      mem_toFinset.mpr (hE (mem_toFinset.mp hi))
    unfold H
    rw [toFinset_diff,add_comm _ (∑ i ∈ (Z.active r).toFinset \ E.toFinset, g i),Finset.sum_sdiff ht]
  have he : ∑ i ∈ E.toFinset, g i ≤
      loss (Z.T F D r) G + m*((Z.W F).ncard + (Z.exempt r).ncard + price n k) := by
    have he' : E.toFinset.card ≤ m := by
      rw [← ncard_eq_toFinset_card']
      exact (ncard_le_ncard hE).trans_eq (Z.groups.count _)
    apply (Finset.sum_le_sum (s:=E.toFinset) (fun i hi => s.loss_at hv (mem_toFinset.mp hi))).trans
    rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul]
    exact Nat.add_le_add (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) (Nat.mul_le_mul_right _ he')
  have hd : ∑ i ∈ H.toFinset, g i ≤ H.ncard*n := by
    apply (Finset.sum_le_sum (s:=H.toFinset) (fun i _ => show g i ≤ n from
      (ncard_le_ncard diff_subset).trans_eq (Z.input.sizes i))).trans
    simp [ncard_eq_toFinset_card']
  rw [← add_assoc]
  exact hsum.le.trans (Nat.add_le_add he hd)

lemma State.low (s : Z.State F D) (hv : Z.U F \ Z.exempt r ⊆ G)
    (hg : rk Z.M G < n-d) : n^2 ≤ k^7 * loss (Z.T F D r) G := by
  have hG : G.ncard ≤ n := by
    by_contra! hn
    obtain ⟨I,hi,he⟩ := exists_subset_card_eq (show n-d ≤ G.ncard by omega)
    have ht := rk_mono Z.M hi
    rw [rk_of_indep (Z.girth I he.le),he] at ht
    omega
  exact low_enough Z.par s.marks (Z.groups.gaps r) (s.few r)
    ((Z.low_raw r hG).trans (Nat.mul_le_mul_left _ (s.loss_total hv)))

end Rota.Full.Pruning.Zone
