import Arithmetic.Bases.RepeatedPoints.RotaFullAdjustBalance
/-! Remaining mass and its conditional distribution on passive open slots. -/

noncomputable section
open scoped Classical
namespace Rota.Full.Adjust
open Set Girth

variable {β ι : Type*} [Fintype β] [Fintype ι]
  {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}
  {X : Config M B n d L h k m} {Y : Template X}
  {Z : Action β ι L h} {p : β}

def closedMass (Y : Template X) (p : β) (w : ι → Block L h → ℝ) (i : ι)
    (s : Block L h) : ℝ := if flexible X Y.S p s then 0 else w i s

def openMass (Y : Template X) (p : β) (w : ι → Block L h → ℝ) (i : ι)
    (s : Block L h) : ℝ := if flexible X Y.S p s then w i s else 0

def rest (Y : Template X) (p : β) (w : ι → Block L h → ℝ) (i : ι) : ℝ :=
  1 - ∑ s, closedMass Y p w i s

def fraction (Y : Template X) (p : β) (w : ι → Block L h → ℝ) (i : ι)
    (s : Block L h) : ℝ := openMass Y p w i s / rest Y p w i

lemma split_mass (Y : Template X) (p : β) (w : ι → Block L h → ℝ) (i : ι) (s : Block L h) :
    closedMass Y p w i s + openMass Y p w i s = w i s := by
  unfold closedMass openMass
  split <;> simp

namespace Corrected
variable {w : ι → Block L h → ℝ} (C : Corrected Y Z p w) (H : Special X Y Z)
include C

lemma closed_total (s : Block L h) : ∑ i, closedMass Y p w i s = quota Y p s := by
  by_cases hf : flexible X Y.S p s
  · simp [closedMass,hf,quota,Y.reserve p s hf]
  simp only [closedMass,if_neg hf,C.cols s hf]

lemma fraction_zero {i : ι} {s : Block L h}
    (hn : ¬(p ∈ remainder B Z i ∧ s ∈ X.passive i ∧ flexible X Y.S p s)) :
    fraction Y p w i s = 0 := by
  unfold fraction openMass
  split
  · rename_i hf
    rw [C.zero (fun hh ↦ hn ⟨hh.1,hh.2,hf⟩),zero_div]
  exact zero_div _

include H

lemma closed_nonneg (i : ι) (s : Block L h) : 0 ≤ closedMass Y p w i s := by
  unfold closedMass
  split
  · exact le_rfl
  exact C.nonneg H i s

lemma rest_nonneg (i : ι) : 0 ≤ rest Y p w i := by
  unfold rest
  apply sub_nonneg.mpr
  refine le_trans ?_ ((C.total H i).le.trans (bit_le_one _))
  refine Finset.sum_le_sum fun s _ ↦ ?_
  unfold closedMass
  split
  · exact C.nonneg H i s
  exact le_rfl

lemma rest_total {i : ι} (hi : p ∈ remainder B Z i) :
    ∑ s, openMass Y p w i s = rest Y p w i := by
  have ha := C.total H i
  rw [bit,if_pos hi] at ha
  rw [rest,eq_sub_iff_add_eq,add_comm,← Finset.sum_add_distrib]
  simp_rw [split_mass]
  exact ha

lemma rest_sum {i : ι} (hi : p ∈ remainder B Z i) :
    rest Y p w i =
      ∑ s ∈ {s ∈ X.passive i | flexible X Y.S p s}.toFinset, w i s := by
  rw [← C.rest_total H hi]
  unfold openMass
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_subset
  · intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_toFinset.mp hs).2⟩
  intro s hs hn
  exact C.zero (fun hh ↦ hn (mem_toFinset.mpr ⟨hh.2,(Finset.mem_filter.mp hs).2⟩))

lemma rest_ordinary {i : ι} (hi : p ∈ remainder B Z i) (hr : 0 < rest Y p w i) :
    X.smallPoint p := by
  by_contra hn
  have hz (s : Block L h) : openMass Y p w i s = 0 :=
    if_neg (fun hh : flexible X Y.S p s ↦ hn hh.1)
  rw [← C.rest_total H hi] at hr
  simp [hz] at hr

lemma rest_lower {i : ι} (hi : p ∈ remainder B Z i) (ho : X.smallPoint p) :
    1 / (L:ℝ)^6 ≤ rest Y p w i := by
  let V := {s ∈ X.passive i | flexible X Y.S p s}
  have hn : (k:ℝ) ≤ 16 * (L:ℝ) * V.ncard := by exact_mod_cast Y.available_flex ho i
  have hh (s : Block L h) (hs : s ∈ V.toFinset) :
      1 / ((k:ℝ)*L^3) / 2 ≤ w i s := by
    exact (div_le_div_of_nonneg_right (Y.v_lower p ho.2 s) (by norm_num)).trans
      (C.bounds H hi (mem_toFinset.mp hs).1).1
  rw [C.rest_sum H hi]
  refine le_trans ?_ (Finset.card_nsmul_le_sum _ _ _ hh)
  rw [nsmul_eq_mul,← Set.ncard_eq_toFinset_card']
  have hk := X.par.rkp
  have hL := X.par.rLp
  have hh : 0 ≤ (L:ℝ)*V.ncard := by positivity
  field_simp
  linarith only [hn,mul_le_mul_of_nonneg_right (low_power X.par (q:=2) (by decide)) hh,
    hh]

lemma rest_pos {i : ι} (hi : p ∈ remainder B Z i) (ho : X.smallPoint p) :
    0 < rest Y p w i :=
  lt_of_lt_of_le (by have := X.par.rLp; positivity) (C.rest_lower H hi ho)

lemma fraction_total {i : ι} (hi : p ∈ remainder B Z i) (ho : X.smallPoint p) :
    ∑ s, fraction Y p w i s = 1 := by
  unfold fraction
  rw [← Finset.sum_div,C.rest_total H hi,div_self (C.rest_pos H hi ho).ne']

lemma fraction_mean {i : ι} (hi : p ∈ remainder B Z i) (s : Block L h) :
    closedMass Y p w i s + rest Y p w i * fraction Y p w i s = w i s := by
  by_cases hf : flexible X Y.S p s
  · rw [fraction,mul_div_cancel₀ _ (C.rest_pos H hi hf.1).ne']
    exact split_mass Y p w i s
  simp [fraction,openMass,closedMass,hf]

lemma fraction_range {i : ι} (hi : p ∈ remainder B Z i)
    {s : Block L h} (hs : s ∈ X.passive i) (hf : flexible X Y.S p s) :
    1/(10*(k:ℝ)) ≤ fraction Y p w i s ∧ fraction Y p w i s ≤ 100*(L:ℝ)/k := by
  let V := {t ∈ X.passive i | flexible X Y.S p t}
  have hn : (k:ℝ) ≤ 16*(L:ℝ)*V.ncard := by exact_mod_cast Y.available_flex hf.1 i
  have hm : (V.ncard:ℝ) ≤ k := by
    exact_mod_cast (Set.ncard_le_card V).trans_eq
      ((Nat.card_eq_fintype_card).trans X.par.card_block)
  have hb (t : Block L h) (ht : t ∈ V.toFinset) :
      Y.v p s/2 ≤ w i t ∧ w i t ≤ 3*Y.v p s := by
    have h := mem_toFinset.mp ht
    rw [Y.v_equal p s t hf h.2]
    exact C.bounds H hi h.1
  have hlo : V.ncard * (Y.v p s/2) ≤ rest Y p w i := by
    rw [C.rest_sum H hi, Set.ncard_eq_toFinset_card',← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ (fun t ht ↦ (hb t ht).1)
  have hhi : rest Y p w i ≤ V.ncard * (3*Y.v p s) := by
    rw [C.rest_sum H hi, Set.ncard_eq_toFinset_card',← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ (fun t ht ↦ (hb t ht).2)
  have hk := X.par.rkp
  have hl := X.par.rLp
  have hp : 0 < Y.v p s := positive Y hf.1.2
  have hh := C.bounds H hi hs
  have hr := C.rest_pos H hi hf.1
  rw [fraction,openMass,if_pos hf]
  constructor
  · rw [div_le_div_iff₀ (by positivity) hr]
    linarith only [hhi,mul_le_mul_of_nonneg_right hm hp.le,
      mul_le_mul_of_nonneg_right hh.1 hk.le,mul_nonneg hk.le hp.le]
  rw [div_le_div_iff₀ hr hk]
  linarith only [mul_le_mul_of_nonneg_right hh.2 hk.le,
    mul_le_mul_of_nonneg_right hn hp.le,mul_le_mul_of_nonneg_left hlo hl.le,
    mul_nonneg hl.le hr.le]

end Corrected
end Rota.Full.Adjust
