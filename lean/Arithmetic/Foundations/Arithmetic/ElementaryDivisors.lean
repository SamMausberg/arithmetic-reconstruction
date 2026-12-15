import Lean

namespace ElementaryDivisors

def imageLength (ds : List Nat) (j t : Nat) : Nat :=
  match ds with
  | [] => 0
  | d :: xs => min j (d - t) + imageLength xs j t

def remaining (ds : List Nat) (t : Nat) : Nat :=
  match ds with
  | [] => 0
  | d :: xs => (if t < d then 1 else 0) + remaining xs t

theorem transition (a j t d : Nat) (h : a ≤ j) :
    j - max a (j + t - d) = min (j - a) (d - t) := by
  omega

theorem drop (ds : List Nat) (j t : Nat) (h : ∀ d ∈ ds, d ≤ j) :
    imageLength ds j t = imageLength ds j (t + 1) + remaining ds t := by
  induction ds with
  | nil => rfl
  | cons d xs ih =>
    have hd : d ≤ j := h d (by simp)
    have hr := ih (fun x hx => h x (by simp [hx]))
    simp only [imageLength, remaining]
    split <;> omega

theorem rise (ds : List Nat) (j : Nat) :
    imageLength ds (j + 1) 0 = imageLength ds j 0 + remaining ds j := by
  induction ds with
  | nil => rfl
  | cons d xs ih =>
    simp only [imageLength, remaining]
    split <;> omega

theorem vanish (ds : List Nat) (j t : Nat) (hj : 0 < j) :
    imageLength ds j t = 0 ↔ ∀ d ∈ ds, d ≤ t := by
  induction ds with
  | nil => simp [imageLength]
  | cons d xs ih =>
    simp only [imageLength, List.forall_mem_cons]
    rw [← ih]
    omega


end ElementaryDivisors
