import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
Comparison of weighted row selections by their tails. We only require
the cardinality estimate at strict jumps of the weight.
-/
noncomputable section
namespace RankExpander

open Finset
variable {n r : ℕ}

def jump (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  w i - if h : 0 < i.val then w ⟨i.val-1,by omega⟩ else 0

lemma jump_nonneg {w : Fin n → ℝ} (hw : Monotone w) (hp : ∀ i, 0 ≤ w i)
    (i : Fin n) : 0 ≤ jump w i := by
  unfold jump
  split
  · apply sub_nonneg.mpr
    apply hw
    change i.val - 1 ≤ i.val
    omega
  · simp [hp]

lemma jump_strict {w : Fin n → ℝ} (hw : Monotone w) {i : Fin n}
    (hi : 0 < jump w i) {j k : Fin n} (hj : j < i) (hk : i ≤ k) :
    w j < w k := by
  have hp : 0 < i.val := by omega
  unfold jump at hi
  rw [dif_pos hp] at hi
  exact lt_of_le_of_lt (hw (show j ≤ (⟨i.val-1,by omega⟩ : Fin n) by
    change j.val ≤ i.val - 1
    omega)) (lt_of_lt_of_le (sub_pos.mp hi) (hw hk))

lemma partial_sum_jump (w : Fin n → ℝ) (i : Fin n) :
    (∑ j ∈ univ.filter (fun j => j ≤ i), jump w j) = w i := by
  obtain ⟨i,h⟩ := i
  induction i with
  | zero =>
    have he : univ.filter (fun j : Fin n => j ≤ ⟨0,h⟩) = {⟨0,h⟩} := by
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_singleton,Fin.ext_iff]
      change j.val ≤ 0 ↔ j.val = 0
      omega
    simp [he,jump]
  | succ i ih =>
    let k : Fin n := ⟨i, by omega⟩
    let j : Fin n := ⟨i+1,h⟩
    have he : univ.filter (fun a : Fin n => a ≤ j) =
        insert j (univ.filter (fun a => a ≤ k)) := by
      ext a
      simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
      change a.val ≤ i+1 ↔ a.val = i+1 ∨ a.val ≤ i
      omega
    have hn : j ∉ univ.filter (fun a => a ≤ k) := by
      simp only [mem_filter,mem_univ,true_and]
      change ¬ i+1 ≤ i
      omega
    rw [he,sum_insert hn,ih]
    simp [jump,j]

lemma sum_jump {w : Fin n → ℝ} {M : ℝ} (hm : 0 ≤ M) (hb : ∀ i, w i ≤ M) :
    (∑ j, jump w j) ≤ M := by
  cases n with
  | zero => simpa using hm
  | succ n =>
    have h := partial_sum_jump w (Fin.last n)
    simp only [Fin.le_last,filter_true] at h
    exact h.le.trans (hb _)

lemma rearrange_jump (w : Fin n → ℝ) (f : Fin r → Fin n) :
    (∑ j, w (f j)) =
    ∑ i, jump w i * ((univ.filter (fun j => i ≤ f j)).card : ℝ) := by
  calc
    (∑ j, w (f j)) = ∑ j, ∑ i ∈ univ.filter (fun i => i ≤ f j), jump w i :=
      sum_congr rfl fun j _ => (partial_sum_jump w _).symm
    _ = _ := by
      simp_rw [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [← sum_filter]
      simp [mul_comm]

theorem weight_bound {w : Fin n → ℝ} {D M : ℝ} (f : Fin r → Fin n)
    (hw : Monotone w) (hp : ∀ i, 0 ≤ w i) (hb : ∀ i, w i ≤ M)
    (hd : 0 ≤ D) (hm : 0 ≤ M)
    (h : ∀ i, 0 < jump w i →
      2 * ((univ.filter (fun j => i ≤ f j)).card : ℝ) ≤
        ((univ.filter (fun j => i ≤ j)).card : ℝ) + D) :
    2 * (∑ j, w (f j)) ≤ (∑ i, w i) + D * M := by
  rw [rearrange_jump w f]
  have he := rearrange_jump w (fun i => i)
  rw [he]
  have aux : 2 * (∑ i, jump w i * ((univ.filter (fun j => i ≤ f j)).card : ℝ)) ≤
      ∑ i, (jump w i * ((univ.filter (fun j => i ≤ j)).card : ℝ) + D * jump w i) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rcases (jump_nonneg hw hp i).eq_or_lt with hz|hz
    · rw [← hz]
      simp
    · nlinarith only [mul_le_mul_of_nonneg_left (h i hz) hz.le]
  rw [sum_add_distrib,← mul_sum] at aux
  exact aux.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_jump hm hb) hd))

end RankExpander
