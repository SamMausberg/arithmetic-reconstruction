import Arithmetic.Bases.RepeatedPoints.RotaFullAdjustTarget
/-! Row totals and concentration after correcting the point quotas. -/

noncomputable section
open scoped Classical
namespace Rota.Full.Adjust
open Set Girth

variable {β ι : Type*} [Fintype β] [Fintype ι]
  {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}
  {X : Config M B n d L h k m} {Y : Template X}
  {Z : Action β ι L h} {p : β}

namespace Corrected
variable {w : ι → Block L h → ℝ} (C : Corrected Y Z p w)
include C

lemma zero {i : ι} {s : Block L h}
    (hn : ¬ (p ∈ remainder B Z i ∧ s ∈ X.passive i)) : w i s = 0 := by
  have hh : initial Y Z p i s = 0 := initial_zero hn
  exact (C.keep i s hh.le).trans hh

lemma bounds (H : Special X Y Z) {i : ι} (hi : p ∈ remainder B Z i)
    {s : Block L h} (hs : s ∈ X.passive i) :
    Y.v p s / 2 ≤ w i s ∧ w i s ≤ 3 * Y.v p s := by
  have he := abs_le.mp (C.closeness i s)
  rw [initial,if_pos hi] at he
  have hm := H.rem_unmarked hi
  have hw := Y.w_bound i p hm s hs
  have hv := err_price X.par (Y.v_lower p hm s)
  have hp : 0 < Y.v p s := positive Y hm
  constructor <;> linarith only [he.1,he.2,hw.1,hw.2,hv,hp]

lemma nonneg (H : Special X Y Z) (i : ι) (s : Block L h) : 0 ≤ w i s := by
  by_cases hn : p ∈ remainder B Z i ∧ s ∈ X.passive i
  · exact (div_nonneg (positive Y (H.rem_unmarked hn.1)).le (by norm_num)).trans
      (C.bounds H hn.1 hn.2).1
  rw [C.zero hn]

lemma total (H : Special X Y Z) (i : ι) :
    ∑ s, w i s = bit (p ∈ remainder B Z i) := by
  by_cases hi : p ∈ remainder B Z i
  · exact (C.rows i).trans (initial_sum (H.rem_unmarked hi))
  have hz (s : Block L h) : w i s = 0 := C.zero (fun h ↦ hi h.1)
  simp [hz,bit,hi]

end Corrected

/-- If a finite collection of errors sums to zero, an upper bound on their
pairwise differences bounds every single error. -/
lemma balance {α : Type*} (V : Finset α) (y : α → ℝ) (a : ℝ)
    (hz : ∑ s ∈ V, y s = 0)
    (hd : ∀ s ∈ V, ∀ t ∈ V, |y s - y t| ≤ a) (s : α) (hs : s ∈ V) :
    |y s| ≤ a := by
  have hh := (Finset.abs_sum_le_sum_abs (fun t ↦ (y s - y t)) V).trans
    (Finset.sum_le_sum (fun t ht ↦ hd s hs t ht))
  rw [Finset.sum_sub_distrib,hz,sub_zero,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,
    nsmul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hh
  have hpos := Finset.card_pos.mpr (show V.Nonempty from ⟨s,hs⟩)
  exact le_of_mul_le_mul_left hh (by positivity)

variable (H : Special X Y Z)
include H

lemma initial_balance (i : ι) (s : Block L h) (hs : s ∈ X.passive i) :
    |(X.size s:ℝ) - ∑ p ∈ (remainder B Z i).toFinset, initial Y Z p i s| ≤
      tol n k L 160 + 2 := by
  let V := (X.passive i).toFinset
  let R := (remainder B Z i).toFinset
  have ht (p : β) (hp : p ∈ R) : ∑ t ∈ V, Y.w i p t = 1 := by
    have he : ∑ t ∈ V, Y.w i p t = ∑ t, Y.w i p t :=
      Finset.sum_subset (Finset.subset_univ _) (fun t _ ht ↦
        Y.w_zero i p t (fun h ↦ ht (mem_toFinset.mpr h)))
    exact he.trans (Y.w_total i p (H.rem_unmarked (mem_toFinset.mp hp)))
  have hc : ∑ t ∈ V, (X.size t:ℝ) = R.card := by
    have h0 : ∑ t ∈ V, X.size t = R.card := by
      unfold R
      rw [← Set.ncard_eq_toFinset_card', H.rem_card i]
    exact_mod_cast h0
  let y (t : Block L h) := (X.size t:ℝ) - ∑ p ∈ R, Y.w i p t
  have hz : ∑ t ∈ V, y t = 0 := by
    unfold y
    rw [Finset.sum_sub_distrib, hc, Finset.sum_comm, Finset.sum_congr rfl ht]
    simp
  have hd (t : Block L h) (ht : t ∈ V) (u : Block L h) (hu : u ∈ V) :
      |y t - y u| ≤ tol n k L 160 + 2 := by
    have he := H.steady i t (mem_toFinset.mp ht) u (mem_toFinset.mp hu)
    rw [Finset.sum_sub_distrib] at he
    have h1 := abs_le.mp (X.size_real t)
    have h2 := abs_le.mp (X.size_real u)
    unfold y R
    exact abs_le.mpr (by constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,
      (abs_le.mp he).1,(abs_le.mp he).2])
  have hw := balance V y _ hz hd s (mem_toFinset.mpr hs)
  have he : ∑ p ∈ R, initial Y Z p i s = ∑ p ∈ R, Y.w i p s :=
    Finset.sum_congr rfl fun p hp ↦ if_pos (mem_toFinset.mp hp)
  rw [he]
  exact hw

lemma corrected_balance (w : β → ι → Block L h → ℝ) (C : ∀ p, Corrected Y Z p (w p))
    (i : ι) (s : Block L h) (hs : s ∈ X.passive i) :
    |(X.size s:ℝ) - ∑ p ∈ (remainder B Z i).toFinset, w p i s| ≤ tol n k L 50 := by
  have hn : ((remainder B Z i).toFinset.card:ℝ) ≤ n := by
    rw [← Set.ncard_eq_toFinset_card']
    exact_mod_cast (Set.ncard_le_ncard (show remainder B Z i ⊆ B i from fun _ h ↦ h.1)).trans_eq
      (X.input.sizes i)
  have he : |(∑ p ∈ (remainder B Z i).toFinset, w p i s) -
      ∑ p ∈ (remainder B Z i).toFinset, initial Y Z p i s| ≤
      (n:ℝ) * (2 * err k L) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun p _ ↦ (C p).closeness i s)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hn (mul_nonneg (by norm_num) (err_nonneg (k := k) (L := L)))
  rw [abs_sub_comm] at he
  exact (abs_sub_le _ _ _).trans ((add_le_add (initial_balance H i s hs) he).trans
    (balance_error X.par))

end Rota.Full.Adjust
