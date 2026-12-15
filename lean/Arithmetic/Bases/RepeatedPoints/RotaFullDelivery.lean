import Arithmetic.Bases.RepeatedPoints.RotaFullAdjustOpen
import Arithmetic.Bases.RepeatedPoints.RotaFullAssign
/-! Fractional assignments as independent pointwise laws. -/

noncomputable section
open scoped Classical
namespace Rota.Full.Adjust
open Set Girth

variable {β ι : Type*} [Fintype β] [Fintype ι]
  {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}
  {X : Config M B n d L h k m} {Y : Template X}
  {Z : Action β ι L h} {p : β}

def optional (Y : Template X) (p : β) (w : ι → Block L h → ℝ) (i : ι) :
    Option (Block L h) → ℝ
  | none => rest Y p w i
  | some s => closedMass Y p w i s

def amount (Y : Template X) (p : β) : Option (Block L h) → ℕ
  | none => n - ∑ s, quota Y p s
  | some s => quota Y p s

namespace Corrected
variable {w : ι → Block L h → ℝ} (C : Corrected Y Z p w) (H : Special X Y Z)
include C H

lemma optional_nonneg (i : ι) (s : Option (Block L h)) :
    0 ≤ optional Y p w i s := by
  cases s with
  | none => exact C.rest_nonneg H i
  | some s => exact C.closed_nonneg H i s

omit C H in
lemma optional_row (Y : Template X) (p : β) (w : ι → Block L h → ℝ) (i : ι) :
    ∑ s, optional Y p w i s = 1 := by
  rw [Fintype.sum_option]
  simp [optional,rest]

lemma optional_col (s : Option (Block L h)) :
    ∑ i, optional Y p w i s = amount Y p s := by
  cases s with
  | some t => exact C.closed_total t
  | none =>
    have he : ∑ i, rest Y p w i = (n:ℝ) - ∑ s, (quota Y p s:ℝ) := by
      simp only [rest,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
        nsmul_eq_mul,mul_one,X.input.rows]
      rw [Finset.sum_comm]
      simp_rw [C.closed_total]
    have hn : ∑ s, (quota Y p s:ℝ) ≤ n :=
      sub_nonneg.mp (he ▸ (Finset.sum_nonneg
        (s:=Finset.univ) (fun i _ ↦ C.rest_nonneg H i)))
    have h : ∑ s, quota Y p s ≤ n := by exact_mod_cast hn
    simp only [optional,amount,Nat.cast_sub h,Nat.cast_sum,he]

lemma row_law :
    ∃ D : Law (ι → Option (Block L h)),
      (∀ g, 0 < D.mass g → (∀ i, 0 < optional Y p w i (g i)) ∧
       ∀ s, {i | g i = s}.ncard = amount Y p s) ∧
      ∀ i s, D.prob (fun g ↦ g i = s) = optional Y p w i s :=
  assign (optional Y p w) (amount Y p)
    (C.optional_nonneg H) (optional_row Y p w) (C.optional_col H)

omit H in
lemma assigned {i : ι} {s : Block L h} (hp : 0 < optional Y p w i (some s)) :
    p ∈ remainder B Z i ∧ s ∈ X.passive i ∧ ¬ flexible X Y.S p s := by
  change 0 < closedMass Y p w i s at hp
  unfold closedMass at hp
  split at hp
  · exact False.elim (lt_irrefl _ hp)
  rename_i hf
  have hh : p ∈ remainder B Z i ∧ s ∈ X.passive i :=
    by_contra fun hn ↦ hp.ne' (C.zero hn)
  exact ⟨hh.1,hh.2,hf⟩

end Corrected
end Rota.Full.Adjust

namespace Rota.Full
open Set Girth Adjust
variable {β ι : Type*} [Fintype β] [Fintype ι]
  {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}
  {X : Config M B n d L h k m} {Y : Template X}
  {Z : Action β ι L h}

theorem delivery (H : Special X Y Z) : Nonempty (Delivery X Y Z) := by
  choose w C using corrected H
  choose D hD hprob using fun p ↦ (C p).row_law H
  refine ⟨⟨D,(fun i p ↦ fraction Y p (w p) i),?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro p g hg i s hs
    apply (C p).assigned
    rw [← hs]
    exact (hD p g hg).1 i
  · intro p g hg i hi hn
    apply (C p).rest_ordinary H hi
    have h := (hD p g hg).1 i
    rw [hn] at h
    exact h
  · intro p g hg s
    exact (hD p g hg).2 (some s)
  · intro i p hi ho
    rw [hprob]
    exact (C p).rest_lower H hi ho
  · intro i p s hn
    exact (C p).fraction_zero hn
  · intro i p hi s hs hf
    exact (C p).fraction_range H hi hs hf
  · intro i p hi ho
    exact (C p).fraction_total H hi ho
  intro i s hs
  have he (p : β) (hp : p ∈ (remainder B Z i).toFinset) :
      (D p).prob (fun g ↦ g i = some s) +
        (D p).prob (fun g ↦ g i = Option.none) * fraction Y p (w p) i s = w p i s := by
    rw [hprob,hprob]
    exact (C p).fraction_mean H (mem_toFinset.mp hp) s
  rw [Finset.sum_congr rfl he]
  exact corrected_balance H w C i s hs

end Rota.Full
