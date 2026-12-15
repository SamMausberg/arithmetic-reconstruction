import Arithmetic.Bases.RepeatedPoints.RotaFullGapEstimate
import Arithmetic.Bases.RepeatedPoints.RotaFullShuffle

/-! The exact quotas and the common probability vector of each point. -/
noncomputable section
open scoped Classical
namespace Rota.Full
open Set Girth

variable {β ι : Type*} [Fintype β] [Fintype ι]
  {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}

namespace Config
variable (X : Config M B n d L h k m) (g : Shuffle β h)

def quota (p : β) (s : Block L h) : ℕ :=
  if p ∈ ultra B n L then X.gapTarget p s else
    if slot s ∈ X.menu g p then 0 else X.size s

def nominal (p : β) (s : Block L h) : ℝ :=
  if p ∈ ultra B n L then X.gapCost p s else X.price p (slot s) (g p)

lemma quota_le (p : β) (s : Block L h) : X.quota g p s ≤ X.size s := by
  unfold quota gapTarget
  split_ifs <;> omega

lemma quota_full (p : β) (hp : p ∈ ultra B n L) (s : Block L h) (hs : X.gap p ≠ s.1) :
    X.quota g p s = X.size s := by simp [quota,hp,gapTarget,debit,hs]

lemma quota_zero (p : β) (s : Block L h) (hp : flexible X (X.menu g) p s) :
    X.quota g p s = 0 := by simp [quota,hp.1.1,hp.2]

private lemma ideal_sum (p : β) :
    ∑ s : Block L h, bit (slot s ∈ (X.menu g p)ᶜ) * ((n:ℝ)/k) =
      (L:ℝ) * (X.port p).q * ((n:ℝ)/k) := by
  rw [← Finset.sum_mul,sum_slots]
  simp only [slot_of,sum_bit_set,X.menu_few,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]

lemma quota_rest {p : β} (hu : p ∉ ultra B n L) :
    (L:ℝ)^2 * ((freq B p:ℝ) - ∑ s, (X.quota g p s:ℝ)) ≤ 3*n := by
  have h (s : Block L h) :
      bit (slot s ∈ (X.menu g p)ᶜ) * ((n:ℝ)/k) ≤ (X.quota g p s:ℝ)+1 := by
    by_cases hs : slot s ∈ X.menu g p
    · simp [quota,hu,hs]
    have h1 := (abs_le.mp (X.size_real s)).1
    simp only [mem_compl_iff,bit_of_true hs,one_mul,quota,if_neg hu,if_neg hs]
    linarith only [h1]
  have hq := Finset.sum_le_sum (s:=Finset.univ) (fun s _ ↦ h s)
  rw [X.ideal_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    X.par.card_block,mul_one] at hq
  have hl := (X.port p).rest
  rw [show (effective B n L p:ℝ) = freq B p by simp [effective,hu]] at hl
  have hn : (L:ℝ)^2*k ≤ n := by
    refine le_trans ?_ (X.par.rkp' (q:=2) (by decide))
    rw [sq (k:ℝ)]
    exact mul_le_mul_of_nonneg_right (X.par.rlp (by decide)) (by positivity)
  linarith only [hl,hn,mul_le_mul_of_nonneg_left hq (sq_nonneg (L:ℝ))]

lemma nominal_total (p : β) : ∑ s, X.nominal g p s = 1 := by
  by_cases hu : p ∈ ultra B n L
  · simpa [nominal,hu] using X.gapCost_total p
  simp only [nominal,if_neg hu]
  rw [sum_slots]
  simp only [slot_of,X.price_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have := X.par.rLp
  field_simp

lemma nominal_range (p : β) (s : Block L h) :
    1 / ((k:ℝ)*L^3) ≤ X.nominal g p s ∧ X.nominal g p s ≤ (L:ℝ)^6/k := by
  by_cases hu : p ∈ ultra B n L
  · rw [nominal,if_pos hu]
    obtain ⟨hl,hh⟩ := X.gapCost_bound hu s
    have h2 : (2:ℝ) ≤ L := by linarith only [X.par.rL]
    have hk := X.par.rkp
    refine ⟨le_trans ?_ hl,hh.trans ?_⟩
    · apply one_div_le_one_div_of_le (by positivity)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (h2.trans (by simpa using pow_le_pow_right₀ X.par.rL1 (show 1 ≤ 3 by decide))) hk.le
    exact div_le_div_of_nonneg_right (h2.trans (by simpa using pow_le_pow_right₀ X.par.rL1 (show 1 ≤ 6 by decide))) hk.le
  rw [nominal, if_neg hu]
  exact X.price_bound _ _ _

lemma nominal_pos (p : β) (s : Block L h) : 0 < X.nominal g p s := by
  have := X.par.rkp
  have := X.par.rLp
  exact lt_of_lt_of_le (by positivity) (X.nominal_range g p s).1

lemma nominal_small (p : β) (s : Block L h) : X.nominal g p s ≤ 1/100 := by
  refine (X.nominal_range g p s).2.trans ?_
  rw [div_le_div_iff₀ X.par.rkp (by norm_num)]
  linarith only [X.par.Lr (q:=6) (by decide),X.par.rkp]

lemma nominal_equal (p : β) (s t : Block L h)
    (hs : flexible X (X.menu g) p s) (ht : flexible X (X.menu g) p t) :
    X.nominal g p s = X.nominal g p t := by
  simp [nominal, hs.1.1, price, (show g p (slot s) ∈ X.freeSet p from hs.2),
    (show g p (slot t) ∈ X.freeSet p from ht.2)]

lemma nominal_fixed (p : β) (hp : p ∉ X.W) (s : Block L h)
    (hs : ¬ flexible X (X.menu g) p s) :
    |(X.quota g p s:ℝ) - freq B p * X.nominal g p s| ≤ 2 := by
  by_cases hu : p ∈ ultra B n L
  · simpa [nominal,quota,hu] using X.target_close hu s
  have hm : slot s ∉ X.menu g p := fun h ↦ hs ⟨⟨hu,hp⟩,h⟩
  have hq : 0 < (X.port p).q := by
    rw [← X.menu_few g p]
    exact Set.ncard_pos (Set.toFinite _ ) |>.mpr ⟨slot s,hm⟩
  have he := (X.port p).high hq
  rw [show (effective B n L p:ℝ) = freq B p by simp [effective,hu]] at he
  have hm' : g p (slot s) ∉ X.freeSet p := hm
  rw [quota,if_neg hu,if_neg hm,nominal,if_neg hu,price,if_neg hm',he]
  exact (X.size_real s).trans (by norm_num)

end Config
end Rota.Full
