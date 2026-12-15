import Arithmetic.Readers.StorageGiniScalar
import Mathlib.Algebra.Order.Chebyshev

/-!
The squared positive deviations have total at most q−1 times the
squared negative deviations. This allows the scalar estimates to be
combined with no optimization over a simplex.
-/
noncomputable section
open Real
open scoped Classical
namespace ExactStorage

variable {A : Type*} [Fintype A]

def qsize (A : Type*) [Fintype A] : ℝ := Fintype.card A

lemma qsize_ge_two (A : Type*) [Fintype A] [Nontrivial A] : 2 ≤ qsize A := by
  unfold qsize
  exact_mod_cast Fintype.one_lt_card

lemma qsize_gt [Nontrivial A] : 1 < qsize A :=
  lt_of_lt_of_le (by norm_num) (qsize_ge_two A)

lemma qsize_pos [Nontrivial A] : 0 < qsize A := zero_lt_one.trans qsize_gt

lemma qlog_pos [Nontrivial A] : 0 < log (qsize A) := log_pos qsize_gt

lemma dev_split [Nontrivial A] (t : A → ℝ) (ht : mass t = qsize A)
    (u : Finset A) (positive : ∀ a ∈ u, 1 ≤ t a) :
    (∑ a ∈ u, (t a - 1)^2) ≤ (qsize A - 1) * ∑ a ∈ Finset.univ \ u, (t a - 1)^2 := by
  by_cases he : u = ∅
  · rw [he,Finset.sum_empty]
    exact mul_nonneg (sub_nonneg.mpr qsize_gt.le) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have h : (∑ a, (t a - 1)) = 0 := by
    rw [Finset.sum_sub_distrib]
    change mass t - _ = 0
    simp [ht,qsize]
  have hu : ((Finset.univ \ u).card : ℝ) ≤ qsize A - 1 := by
    have a := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
    have k : (Finset.univ \ u).card + 1 ≤ Fintype.card A := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
      have p := Fintype.card_pos (α:=A)
      omega
    rw [le_sub_iff_add_le,qsize]
    exact_mod_cast k
  have split := Finset.sum_sdiff (f:=fun a => t a - 1) (Finset.subset_univ u)
  rw [h] at split
  have p := Finset.sum_sq_le_sq_sum_of_nonneg
    (f:=fun a => t a - 1) (s:=u) (fun a ha => sub_nonneg.mpr (positive a ha))
  apply p.trans
  rw [show (∑ a ∈ u, (t a - 1)) = -∑ a ∈ Finset.univ \ u, (t a - 1) from by
    linarith only [split],neg_sq]
  exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_right hu
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

lemma gRem_sum_many [Nontrivial A] (t : A → ℝ) (nn : ∀ a, 0 ≤ t a)
    (ht : mass t = qsize A) (hc : 3 ≤ qsize A) :
    giniCoeff (qsize A) * (∑ a, (t a-1)^2) ≤ ∑ a, gRem (t a) := by
  let u := Finset.univ.filter (fun a => 1 ≤ t a)
  let v := Finset.univ \ u
  have hi (a : A) (ha : a ∈ u) : 1 ≤ t a := (Finset.mem_filter.mp ha).2
  have lo (a : A) (ha : a ∈ v) : t a ≤ 1 := by
    have n := (Finset.mem_sdiff.mp ha).2
    exact le_of_not_ge (fun e => n (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))
  have p := Finset.sum_le_sum (s:=u) fun a ha =>
    gRem_tail (hi a ha) ((le_mass nn a).trans_eq ht)
  have b := Finset.sum_le_sum (s:=v) fun a ha => gRem_small (nn a) (lo a ha)
  rw [←Finset.mul_sum] at p
  simp only [div_eq_mul_inv,←Finset.sum_mul] at b
  have f := tail_mix hc (dev_split t ht u hi)
    (add_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have g := Finset.sum_sdiff (f:=fun a => gRem (t a)) (Finset.subset_univ u)
  have z := Finset.sum_sdiff (f:=fun a => (t a-1)^2) (Finset.subset_univ u)
  rw [←g,←z,add_comm (∑ _ ∈ _, _),add_comm (∑ _ ∈ _, gRem _)]
  exact f.trans (add_le_add p (by simpa only [div_eq_mul_inv] using b))

lemma gRem_sum [Nontrivial A] (t : A → ℝ) (nn : ∀ a, 0 ≤ t a) (ht : mass t = qsize A) :
    giniCoeff (qsize A) * (∑ a, (t a-1)^2) ≤ ∑ a, gRem (t a) := by
  have hq : 1 < Fintype.card A := Fintype.one_lt_card
  by_cases h : Fintype.card A = 2
  · obtain ⟨x,y,_,pair⟩ := two_letters h
    have e : qsize A = 2 := by unfold qsize; exact_mod_cast h
    rw [e,pair,pair]
    rw [mass,pair,e] at ht
    exact gRem_binary (nn x) (nn y) ht
  · apply gRem_sum_many t nn ht
    unfold qsize
    exact_mod_cast (show 3 ≤ Fintype.card A by omega)

lemma gRem_mass [Nontrivial A] (t : A → ℝ) (nn : ∀ a, 0 ≤ t a) (ht : mass t = qsize A) :
    2 * log (qsize A) * (∑ a, (t a-1)^2) ≤
      3 * (qsize A-1) * (qsize A * log (qsize A) - ent t) := by
  have p := gRem_sum t nn ht
  rw [giniCoeff,div_mul_eq_mul_div,div_le_iff₀
    (mul_pos (by norm_num) (sub_pos.mpr qsize_gt))] at p
  have k : (∑ a, gRem (t a)) = qsize A * log (qsize A) - ent t := by
    rw [ent_expand,ht]
    simp only [gRem,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    have n : (∑ _ : A, (1:ℝ)) = qsize A := by simp [qsize]
    rw [n]
    unfold mass at ht
    linarith only [ht]
  rw [k, mul_comm (_ - _ : ℝ)] at p
  exact p

end ExactStorage
end
