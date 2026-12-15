import Arithmetic.Bases.Binary.RotaBinDual
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod

open Matrix
namespace Rota.Field5.Binary.Orbit

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

lemma zip_left {α β : Type*} {l : List α} {r : List β} (hl : l.length = r.length)
    {x : α} (hx : x ∈ l) : ∃ y, (x,y) ∈ l.zip r := by
  induction l generalizing r with
  | nil => simp at hx
  | cons a l ih =>
    cases r with
    | nil => simp at hl
    | cons b r =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨b,by simp⟩
      obtain ⟨y,hy⟩ := ih hl hx
      exact ⟨y,by simp [hy]⟩

lemma parity_sum {x : ℕ} (hx : x < 32) :
    (∑ i : Idx, if x.testBit i.val then (1 : K) else 0) = if parity x then 1 else 0 := by
  have h : ∀ y : Fin 32,
      (∑ i : Idx, if y.val.testBit i.val then (1 : K) else 0) = if parity y.val then 1 else 0 := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
    decide +kernel
  exact h ⟨x,hx⟩

lemma dual_pair (u : ℕ) (z : Idx → ℕ) (i j : Idx) :
    (((decode (get u))ᵀ * decode z) i j) =
      if parity (get u i &&& z j) then 1 else 0 := by
  have hu : get u i ≤ 31 := Nat.and_le_right
  have hv : get u i &&& z j < 32 := lt_of_le_of_lt Nat.and_le_left (by omega)
  rw [← parity_sum hv,Matrix.mul_apply]
  refine Finset.sum_congr rfl ?_
  intro k _
  simp only [transpose_apply,decode,of_apply,Nat.testBit_and]
  cases (get u i).testBit k.val <;> cases (z j).testBit k.val <;> simp

lemma check_iff {u : ℕ} {z : Idx → ℕ} (h : check (z,u) = true) (i j : Idx) :
    parity (get u i &&& z j) = (i == j) := by
  simp only [check,Bool.and_eq_true] at h
  have hi : rowOk z u i = true := by
    fin_cases i
    · exact h.1.1.1.1
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  simp only [rowOk,Bool.and_eq_true,beq_iff_eq] at hi
  fin_cases j
  · exact hi.1.1.1.1
  · exact hi.1.1.1.2
  · exact hi.1.1.2
  · exact hi.1.2
  · exact hi.2

theorem decode_ne {z : Idx → ℕ} (hz : z ∈ reps) : (decode z).det ≠ 0 := by
  obtain ⟨u,hu⟩ := zip_left (r := duals) (by decide +kernel) hz
  have h := List.all_eq_true.mp checked (z,u) hu
  have hi : (decode (get u))ᵀ * decode z = 1 := by
    ext i j
    simp only [dual_pair,check_iff h,Matrix.one_apply,beq_iff_eq]
  have he := congrArg Matrix.det hi
  rw [Matrix.det_mul,Matrix.det_one] at he
  exact right_ne_zero_of_mul (he.symm ▸ one_ne_zero)

end Rota.Field5.Binary.Orbit
