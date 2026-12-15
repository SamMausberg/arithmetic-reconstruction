import Arithmetic.Bases.RepeatedPoints.RotaFullAdjustCost
/-! Corrected pointwise weight matrices for the remaining entries. -/

noncomputable section
open scoped Classical
namespace Rota.Full.Adjust
open Set Girth

variable {β ι : Type*} [Fintype β] [Fintype ι]
  {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}
  {X : Config M B n d L h k m} {Y : Template X}
  {Z : Action β ι L h} {p : β}

/-- The total transfer to the columns whose quotas must be integers. -/
def debit (Y : Template X) (Z : Action β ι L h) (p : β) (s : Block L h) : ℝ :=
  if flexible X Y.S p s then 0 else (Y.q p s:ℝ) - ∑ i, initial Y Z p i s

/-- A uniform transfer among the flexible columns. -/
def credit (Y : Template X) (Z : Action β ι L h) (p : β) : ℝ :=
  (∑ s, debit Y Z p s) / {s | flexible X Y.S p s}.ncard

def target (Y : Template X) (Z : Action β ι L h) (p : β) (s : Block L h) : ℝ :=
  (∑ i, initial Y Z p i s) + debit Y Z p s - bit (flexible X Y.S p s) * credit Y Z p

lemma target_fixed (s : Block L h) (hs : ¬ flexible X Y.S p s) :
    target Y Z p s = Y.q p s := by
  unfold target debit bit
  rw [if_neg hs,if_neg hs]
  ring

variable (H : Special X Y Z)
include H

lemma ultra_debit (hu : p ∈ ultra B n L) (hw : p ∉ X.W) :
    ∑ s, debit Y Z p s = 0 := by
  have hn (s : Block L h) : ¬ flexible X Y.S p s := fun h ↦ h.1.1 hu
  have hq : ∑ s, (Y.q p s:ℝ) = freq B p := by exact_mod_cast Y.ultra_all p hw hu
  have hc := live_count B Z p
  rw [H.ultra_free hu hw,Set.ncard_empty,add_zero] at hc
  simp only [debit,if_neg (hn _),Finset.sum_sub_distrib,initial_total hw,hq,hc,sub_self]

omit H in
lemma flex_pos (Y : Template X) (hp : X.smallPoint p) :
    0 < ({s | flexible X Y.S p s}.ncard:ℝ) := by
  have hh : 0 < {s | flexible X Y.S p s}.ncard := by
    have h := X.par.kpos.trans_le (Y.many_flex hp)
    exact Nat.pos_of_mul_pos_left h
  exact_mod_cast hh

lemma target_tot (hw : p ∉ X.W) :
    ∑ s, target Y Z p s = ∑ s, ∑ i, initial Y Z p i s := by
  have hb := bit_sum (univ : Set (Block L h)) (flexible X Y.S p)
  simp at hb
  have he : ({s | flexible X Y.S p s}.ncard:ℝ) * credit Y Z p = ∑ s, debit Y Z p s := by
    unfold credit
    by_cases hu : p ∈ ultra B n L
    · rw [ultra_debit H hu hw,zero_div,mul_zero]
    exact mul_div_cancel₀ _ (flex_pos Y ⟨hu,hw⟩).ne'
  simp only [target,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.sum_mul, hb,he,add_sub_cancel_right]

lemma credit_bound (hp : p ∈ heavy B n k) (hw : p ∉ X.W) :
    |credit Y Z p| ≤ err k L * ((freq B p:ℝ)/2) := by
  by_cases hu : p ∈ ultra B n L
  · rw [credit,ultra_debit H hu hw,zero_div,abs_zero]
    exact mul_nonneg (err_nonneg (k := k) (L := L)) (by positivity)
  have ho : X.smallPoint p := ⟨hu,hw⟩
  have hf := flex_pos Y ho
  have he (s : Block L h) : |debit Y Z p s| ≤ tol (freq B p) k L 120 := by
    unfold debit
    split
    · rw [abs_zero]; unfold tol; positivity
    exact initial_cost H hp hw s (by assumption)
  have ha : |∑ s, debit Y Z p s| ≤ k * tol (freq B p) k L 120 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun s _ ↦ he s)).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,X.par.card_block]
  have hn : (k:ℝ) ≤ 8*(L:ℝ)*{s | flexible X Y.S p s}.ncard := by
    exact_mod_cast Y.many_flex ho
  have hm : 0 ≤ tol (freq B p) k L 120 := by unfold tol; positivity
  refine le_trans ?_ (error_correct X.par (X.input.support p))
  rw [credit,abs_div,abs_of_pos hf,div_le_iff₀ hf]
  exact ha.trans ((mul_le_mul_of_nonneg_right hn hm).trans_eq (by ring))

lemma target_bound (hp : p ∈ heavy B n k) (hw : p ∉ X.W) (s : Block L h) :
    |target Y Z p s - ∑ i, initial Y Z p i s| ≤ err k L * ((freq B p:ℝ)/2) := by
  by_cases hf : flexible X Y.S p s
  · unfold target debit bit
    rw [if_pos hf,if_pos hf,one_mul,add_zero,sub_right_comm,sub_self,zero_sub,abs_neg]
    exact credit_bound H hp hw
  rw [target_fixed s hf]
  exact (initial_cost H hp hw s hf).trans (tol_correct X.par (X.input.support p))

omit H in
def quota (Y : Template X) (p : β) (s : Block L h) : ℕ :=
  if p ∈ X.W then 0 else Y.q p s

/-- Partial matrix constraints after transferring mass between the fixed slots. -/
structure Corrected (Y : Template X) (Z : Action β ι L h) (p : β)
    (w : ι → Block L h → ℝ) : Prop where
  rows : ∀ i, ∑ s, w i s = ∑ s, initial Y Z p i s
  cols : ∀ s, ¬ flexible X Y.S p s → ∑ i, w i s = quota Y p s
  closeness : ∀ i s, |w i s - initial Y Z p i s| ≤ 2 * err k L
  keep : ∀ i s, initial Y Z p i s ≤ 0 → w i s = initial Y Z p i s

lemma unchanged (hp : ∀ s, ¬ flexible X Y.S p s → p ∈ X.W) :
    Corrected Y Z p (initial Y Z p) := by
  have hn : 0 ≤ 2 * err k L := mul_nonneg (by norm_num) (err_nonneg (k := k) (L := L))
  refine ⟨fun _ ↦ rfl, ?_, by simpa using fun (_ : ι) (_ : Block L h) ↦ hn,fun _ _ _ ↦ rfl⟩
  intro s hs
  have hw := hp s hs
  have hz (i : ι) : initial Y Z p i s = 0 :=
    initial_zero (fun hh ↦ H.rem_unmarked hh.1 hw)
  simp [hz,quota,hw]

theorem corrected (p : β) : ∃ w, Corrected Y Z p w := by
  by_cases hw : p ∈ X.W
  · exact ⟨_,unchanged H (fun _ _ ↦ hw)⟩
  by_cases hp : p ∈ heavy B n k
  · have hk : 0 < ((univ : Set (Block L h)).ncard:ℝ) := by
      rw [Set.ncard_univ,Nat.card_eq_fintype_card,X.par.card_block]
      exact X.par.rkp
    have ha : 0 < (freq B p:ℝ) := by exact_mod_cast X.input.support p
    obtain ⟨w,hr,hc,he,hz⟩ := correct (initial Y Z p) univ (target Y Z p)
      hk (by simpa using target_tot H hw)
      (fun s hs ↦ (hs trivial).elim) (err k L) ((freq B p:ℝ)/2)
      (err_nonneg (k := k) (L := L)) (by positivity)
      (fun s _ ↦ target_bound H hp hw s) (fun s _ t _ ↦ initial_avail H hp hw s t)
    exact ⟨w,hr,fun s hs ↦ by rw [hc,target_fixed s hs,quota,if_neg hw],he,hz⟩
  have hf (s : Block L h) : flexible X Y.S p s := by
    refine ⟨⟨fun hh ↦ hp (X.ultra_heavy hh),hw⟩,?_⟩
    rw [Y.small p hp]
    trivial
  exact ⟨_,unchanged H (fun s hs ↦ (hs (hf s)).elim)⟩

end Rota.Full.Adjust
