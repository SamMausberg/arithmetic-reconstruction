import Arithmetic.Bases.Binary.RotaBinDefs

/-!
# Counting entries of a packed array

Each digit is a number of at most w bits and the radix is 2^(w+1). Adding
2^w-k to every digit puts a one in the spare position precisely for entries
at least k. Reducing twice the isolated high bits modulo radix minus one
then counts those entries.
-/
namespace Rota.Field5.Binary
variable {α : Type*}

def pack (w : ℕ) : List α → (α → ℕ) → ℕ
  | [], _ => 0
  | x :: l, f => f x + 2^(w+1) * pack w l f

theorem pack_add (w : ℕ) (l : List α) (f g : α → ℕ) :
    pack w l f + pack w l g = pack w l (fun x ↦ f x + g x) := by
  induction l with
  | nil => simp [pack]
  | cons x l ih => simp only [pack,← ih]; ring

theorem pack_const (w : ℕ) (l : List α) (a : ℕ) :
    pack w l (fun _ ↦ 1) * a = pack w l (fun _ ↦ a) := by
  induction l with
  | nil => simp [pack]
  | cons x l ih =>
    have ha := congrArg (fun y ↦ a + 2^(w+1) * y) ih
    simp only [pack]; exact (by ring : _ = a + 2^(w+1) * (pack w l (fun _ ↦ 1) * a)).trans ha

lemma digit_and {n x y : ℕ} (hx : x < 2^n) (hy : y < 2^n) (a b : ℕ) :
    (x + 2^n * a) &&& (y + 2^n * b) = (x &&& y) + 2^n * (a &&& b) := by
  conv => lhs; rw [← Nat.mod_add_div ((x + 2^n * a) &&& (y + 2^n * b)) (2^n)]
  rw [Nat.and_mod_two_pow,Nat.and_div_two_pow,Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,zero_add,zero_add]

theorem pack_and (w : ℕ) (l : List α) (f g : α → ℕ)
    (hf : ∀ x ∈ l, f x < 2^(w+1)) (hg : ∀ x ∈ l, g x < 2^(w+1)) :
    pack w l f &&& pack w l g = pack w l (fun x ↦ f x &&& g x) := by
  induction l with
  | nil => simp [pack]
  | cons x l ih =>
    simp only [List.forall_mem_cons] at hf hg
    simp only [pack,digit_and hf.1 hg.1,ih hf.2 hg.2]

lemma digit_top {w a k : ℕ} (ha : a < 2^w) (hk : k ≤ 2^w) :
    (a + (2^w-k)) &&& 2^w = if k ≤ a then 2^w else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : w = j
  · subst j
    rw [Nat.testBit_and,Nat.testBit_two_pow_self,Bool.and_true]
    by_cases h : k ≤ a
    · rw [if_pos h, Nat.testBit_two_pow_self,show a + (2^w-k) = 2^w + (a-k) by omega,
        Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (by omega)]
      rfl
    rw [if_neg h,Nat.testBit_lt_two_pow (by omega),Nat.zero_testBit]
  simp [Nat.testBit_and,hj]
  split <;> simp [hj]

private lemma top_count (w : ℕ) (l : List α) (p : α → Bool) :
    pack w l (fun x ↦ if p x then 2^w else 0) * 2 ≡ l.countP p [MOD 2^(w+1)-1] := by
  have hm := Nat.modEq_sub (show 1 ≤ 2^(w+1) from Nat.two_pow_pos _)
  induction l with
  | nil => simp [pack]; exact Nat.ModEq.refl _
  | cons x l ih =>
    have h := hm.mul ih
    rw [one_mul] at h
    rw [pack,List.countP_cons,add_mul,mul_assoc]
    rw [add_comm ((if p x then 2^w else 0) * 2)]
    refine h.add ?_
    split
    · rwa [← pow_succ]
    · rw [zero_mul]

def pack_ge (w P ones k : ℕ) : ℕ :=
  (((P + ones * (2^w-k)) &&& (ones * 2^w)) * 2) % (2^(w+1)-1)

theorem pack_ge_eq (w : ℕ) (l : List α) (f : α → ℕ) (k : ℕ)
    (hf : ∀ x ∈ l, f x < 2^w) (hk : k ≤ 2^w) (hl : l.length < 2^(w+1)-1) :
    pack_ge w (pack w l f) (pack w l (fun _ ↦ 1)) k =
      l.countP (fun x ↦ decide (k ≤ f x)) := by
  have h : 2^w < (2:ℕ)^(w+1) := by rw [pow_succ]; have := Nat.two_pow_pos w; omega
  have ha (x) (hx : x ∈ l) : f x + (2^w-k) < 2^(w+1) := by
    have := hf x hx
    rw [pow_succ]
    omega
  rw [pack_ge,pack_const,pack_const,pack_add,pack_and _ _ _ _ ha (fun _ _ ↦ h)]
  have he : pack w l (fun x ↦ f x + (2^w-k) &&& 2^w) =
      pack w l (fun x ↦ if decide (k ≤ f x) then 2^w else 0) := by
    clear hl ha
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.forall_mem_cons] at hf
      simp only [pack,digit_top hf.1 hk,decide_eq_true_eq,ih hf.2]
  rw [he]
  exact Eq.trans (top_count w l (fun x ↦ decide (k ≤ f x)))
    (Nat.mod_eq_of_lt (lt_of_le_of_lt List.countP_le_length hl))

end Rota.Field5.Binary
