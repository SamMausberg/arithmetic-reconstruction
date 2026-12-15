import Arithmetic.Bases.RepeatedPoints.RotaFullAdjustBounds
/-! Counting the passive rows available for a given physical point. -/

noncomputable section
open scoped Classical
namespace Rota.Full.Adjust
open Set Girth

variable {β ι : Type*} [Fintype β] [Fintype ι]
  {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}
  {X : Config M B n d L h k m} {Y : Template X}
  {Z : Action β ι L h} {p : β}

def initial (Y : Template X) (Z : Action β ι L h) (p : β) (i : ι) (s : Block L h) : ℝ :=
  if p ∈ remainder B Z i then Y.w i p s else 0

def bad (X : Config M B n d L h k m) (Z : Action β ι L h) (p : β) (s : Block L h) : Set ι :=
  used B Z p ∪ {i | X.buffer i=s ∧ p∈B i} ∪ {i | X.free i ≠ ∅}

lemma not_bad {i : ι} {s : Block L h} (hi : p ∈ B i) (hb : i ∉ bad X Z p s) :
    p ∈ remainder B Z i ∧ s ∈ X.passive i ∧ X.free i = ∅ := by
  have hn : X.free i = ∅ := by_contra fun hh ↦ hb (.inr hh)
  have hz : Z i p = none := by_contra fun hh ↦ hb (.inl (.inl ⟨hi,hh⟩))
  have hu : s ≠ X.buffer i := fun he ↦ hb (.inl (.inr ⟨he.symm,hi⟩))
  exact ⟨⟨hi,hz⟩,fun he ↦ he.elim hu (by simp [hn]),hn⟩

lemma positive (Y : Template X) {s : Block L h} (hw : p ∉ X.W) :
    0 < Y.v p s :=
  lt_of_lt_of_le (by have := X.par.rkp; have := X.par.rLp; positivity) (Y.v_lower p hw s)

lemma initial_pos {i : ι} {s : Block L h} (hw : p ∉ X.W) (hi : p ∈ B i)
    (hb : i ∉ bad X Z p s) : 0 < initial Y Z p i s := by
  obtain ⟨hp,hs,_⟩ := not_bad hi hb
  rw [initial,if_pos hp]
  exact (positive Y hw).trans_le (Y.w_bound i p hw s hs).1

lemma initial_zero {i : ι} {s : Block L h}
    (hn : ¬ (p ∈ remainder B Z i ∧ s ∈ X.passive i)) : initial Y Z p i s = 0 := by
  by_cases hi : p ∈ remainder B Z i
  · rw [initial,if_pos hi,Y.w_zero i p s (fun hs ↦ hn ⟨hi,hs⟩)]
  rw [initial,if_neg hi]

lemma initial_sum {i : ι} (hw : p ∉ X.W) :
    ∑ s, initial Y Z p i s = bit (p ∈ remainder B Z i) := by
  simp [initial,bit,Finset.sum_ite_irrel,Y.w_total i p hw]

lemma initial_total (hw : p ∉ X.W) :
    ∑ s, ∑ i, initial Y Z p i s = ((live B Z p).ncard:ℝ) := by
  rw [Finset.sum_comm]
  have hh := bit_sum (univ : Set ι) (p ∈ remainder B Z ·)
  simp at hh
  simp_rw [initial_sum hw]
  exact hh

variable (H : Special X Y Z)
include H

lemma bad_cap (hp : p ∈ heavy B n k) (hw : p ∉ X.W) (s : Block L h) :
    L^140 * (bad X Z p s).ncard ≤ freq B p := by
  refine le_trans (Nat.mul_le_mul_left _ ?_) (bad_count X.par hp
    (H.sparse p hp hw) (X.groups.few p hp s))
  exact le_trans (Set.ncard_union_le _ _) (Nat.add_le_add (Set.ncard_union_le _ _) X.active_count)

lemma initial_avail (hp : p ∈ heavy B n k) (hw : p ∉ X.W) (s t : Block L h) :
    (freq B p:ℝ)/2 ≤ (bridge (initial Y Z p) s t).ncard := by
  have hsub : {i | p ∈ B i} ⊆ bridge (initial Y Z p) s t ∪ (bad X Z p s ∪ bad X Z p t) := by
    intro i hi
    by_cases hb : i ∈ bad X Z p s ∪ bad X Z p t
    · exact .inr hb
    exact .inl ⟨initial_pos hw hi (fun hh ↦ hb (.inl hh)),
      initial_pos hw hi (fun hh ↦ hb (.inr hh))⟩
  have hc : freq B p ≤ (bridge (initial Y Z p) s t).ncard +
      ((bad X Z p s).ncard + (bad X Z p t).ncard) :=
    (Set.ncard_le_ncard hsub).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_union_le _ _) _))
  have hr : (freq B p:ℝ) ≤ (bridge (initial Y Z p) s t).ncard +
      (((bad X Z p s).ncard:ℝ) + (bad X Z p t).ncard) := by exact_mod_cast hc
  linarith only [hr,pair_half X.par (bad_cap H hp hw s) (bad_cap H hp hw t)]

omit H in
lemma initial_error (hw : p ∉ X.W) (s : Block L h) (i : ι) :
    |bit (p ∈ B i) * Y.v p s - initial Y Z p i s| ≤
      bit (p ∈ B i) * (1 / ((k:ℝ)*L^200)) + bit (i ∈ bad X Z p s) * ((L:ℝ)^6/k) := by
  by_cases hi : p ∈ B i
  · simp only [bit, if_pos hi, one_mul]
    by_cases hb : i ∈ bad X Z p s
    · rw [if_pos hb,one_mul]
      have hu : 0 ≤ initial Y Z p i s := by
        unfold initial
        split
        · exact Y.w_nonneg i p hw s
        exact le_rfl
      have hp : 0 < Y.v p s := positive Y hw
      have hv : initial Y Z p i s ≤ 2*Y.v p s := by
        unfold initial
        split
        · exact Y.w_global i p hw s
        positivity
      have he : 0 ≤ 1 / ((k:ℝ)*L^200) := by positivity
      exact abs_le.mpr ⟨by linarith only [hv,Y.v_upper p hw s,he],
        by linarith only [hu,Y.v_upper p hw s,he]⟩
    obtain ⟨hz,hs,hf⟩ := not_bad hi hb
    rw [if_neg hb,zero_mul,add_zero,initial,if_pos hz,abs_sub_comm]
    exact Y.w_close i hf p hw s hs
  rw [initial_zero (fun hh ↦ hi hh.1.1)]
  have hn := bit_nonneg (i ∈ bad X Z p s)
  have h0 : bit (p ∈ B i) = 0 := if_neg hi
  rw [h0,zero_mul,sub_zero,abs_zero,zero_mul,zero_add]
  positivity

lemma initial_cost (hp : p ∈ heavy B n k) (hw : p ∉ X.W)
    (s : Block L h) (hs : ¬ flexible X Y.S p s) :
    |(Y.q p s:ℝ) - ∑ i, initial Y Z p i s| ≤ tol (freq B p) k L 120 := by
  have hb := bit_sum (univ : Set ι) (p ∈ B ·)
  have hb' := bit_sum (univ : Set ι) (· ∈ bad X Z p s)
  simp at hb hb'
  have hh : |(freq B p:ℝ)*Y.v p s - ∑ i, initial Y Z p i s| ≤
      (freq B p:ℝ)*(1/((k:ℝ)*L^200)) + ((bad X Z p s).ncard:ℝ)*((L:ℝ)^6/k) := by
    have he := Finset.sum_le_sum (s:=Finset.univ)
      (fun i _ ↦ initial_error (Y:=Y) (Z:=Z) hw s i)
    refine le_trans ?_ (le_trans he ?_)
    · unfold freq
      rw [← hb, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hb, hb']
    exact le_rfl
  refine le_trans ?_ (error_sum X.par hp (bad_cap H hp hw s))
  have hx := Y.v_fixed p hw s hs
  have ht := abs_sub_le (Y.q p s:ℝ) ((freq B p:ℝ)*Y.v p s) (∑ i, initial Y Z p i s)
  linarith only [hh,hx,ht]

end Rota.Full.Adjust
