import Arithmetic.Rank.Machines.RankClockRoutes
/-!
The diagonal entries of the exact time, counter and zero-test operators.
-/
namespace RankClock
open LinearMap Module
noncomputable section
variable {K I : Type*} [Field K]

def timeVal : Option ℕ → K
  | none => 0
  | some j => j

def countVal : Option ℕ → K
  | none => 1
  | some j => (tick j).1

def indexVal : Option ℕ → K
  | none => 1
  | some j => (tick j).2

def bitVal : Option ℕ → K
  | none => 0
  | some j => emit j

def updateX (i : Option ℕ) : K :=
  countVal i - 1 + (timeVal i + 1) * indexVal i * bitVal i

def updateB (i : Option ℕ) : K := indexVal i + bitVal i

def plusTime (i : Option ℕ) : K := timeVal i + 1
def minusTime (i : Option ℕ) : K := timeVal i - 1

theorem updateX_step (j : ℕ) :
    (countVal (some (j+1)) : K) = updateX (some j) := next_count j

theorem updateB_step (j : ℕ) :
    (indexVal (some (j+1)) : K) = updateB (some j) := next_index j

theorem time_step (j : ℕ) :
    (timeVal (some (j+1)) : K) = plusTime (some j) := by
  simp [timeVal,plusTime]

theorem mask_diff (p : I → Option ℕ) (x : I → K) :
    diag (mask p) x - diag (mask (starting ∘ p)) x =
    diag (mask (earlier ∘ p)) x := by
  funext i
  cases h : p i with
  | none => simp [mask,h,starting,earlier]
  | some j => cases j <;> simp [mask,h,starting,earlier]

theorem tick_clock (p : I → Option ℕ) (x : I → K) :
    diag (timeVal ∘ p) x + x = diag (plusTime ∘ p) x := by
  funext i
  simp [plusTime,add_mul]

theorem tick_reverse (p : I → Option ℕ) (x : I → K) :
    diag (timeVal ∘ p) x - x = diag (minusTime ∘ p) x := by
  funext i
  simp [minusTime,sub_mul]

theorem tick_X (p : I → Option ℕ) (x : I → K) :
    diag (countVal ∘ p) x - x +
      (diag (timeVal ∘ p) (diag (indexVal ∘ p) (diag (bitVal ∘ p) x)) +
       diag (indexVal ∘ p) (diag (bitVal ∘ p) x)) = diag (updateX ∘ p) x := by
  funext i
  simp [updateX]
  ring

theorem tick_B (p : I → Option ℕ) (x : I → K) :
    diag (indexVal ∘ p) x + diag (bitVal ∘ p) x = diag (updateB ∘ p) x := by
  funext i
  simp [updateB,add_mul]

theorem kill_code (p : I → Option ℕ) (x : I → K) :
    diag (mask (starting ∘ p)) (diag (timeVal ∘ p) x) = 0 := by
  funext i
  cases h : p i with
  | none => simp [mask,h,starting]
  | some j => cases j <;> simp [mask,h,starting,timeVal]

theorem init_X (p : I → Option ℕ) (x : I → K) :
    diag (countVal ∘ p) (diag (mask (starting ∘ p)) x) = 0 := by
  funext i
  cases h : p i with
  | none => simp [mask,h,starting]
  | some j => cases j <;> simp [mask,h,starting,countVal,tick]

theorem init_B (p : I → Option ℕ) (x : I → K) :
    diag (indexVal ∘ p) (diag (mask (starting ∘ p)) x) =
      diag (mask (starting ∘ p)) x := by
  funext i
  cases h : p i with
  | none => simp [mask,h,starting]
  | some j => cases j <;> simp [mask,h,starting,indexVal,tick]

theorem zero_bit (p : I → Option ℕ) (x : I → K) :
    diag (bitVal ∘ p) (diag (countVal ∘ p) x) = 0 := by
  funext i
  cases h : p i with
  | none => simp [h,bitVal]
  | some j => by_cases ht : (tick j).1 = 0 <;> simp [h,bitVal,countVal,emit,ht]

variable [CharZero K]

theorem detect_clock (p : I → Option ℕ) (x : I → K) :
    diag (fun i => (timeVal (p i))⁻¹) (diag (timeVal ∘ p) x) =
      diag (mask p) x - diag (mask (starting ∘ p)) x := by
  rw [mask_diff]
  funext i
  cases h : p i with
  | none => simp [h,mask,earlier,timeVal]
  | some j =>
    cases j with
    | zero => simp [h,mask,earlier,timeVal]
    | succ j =>
      have hn : ((j+1:ℕ):K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      simp only [diag_apply,Function.comp_apply,mask,h,earlier,timeVal,
        Option.isSome_some,if_true,one_mul,inv_mul_cancel_left₀ hn]

theorem inverse_bit (p : I → Option ℕ) (x : I → K) :
    diag (fun i => (countVal (p i))⁻¹) (diag (countVal ∘ p) x) =
      x - diag (bitVal ∘ p) x := by
  funext i
  cases h : p i with
  | none => simp [h,countVal,bitVal]
  | some j =>
    by_cases ht : (tick j).1 = 0
    · simp [h,ht,countVal,bitVal,emit]
    · simp [h,countVal,bitVal,emit,ht]

end
end RankClock
