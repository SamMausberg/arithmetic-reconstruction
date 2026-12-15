import Arithmetic.Bases.FinalRow.RotaSixLists

/-! Interpreting the bit calculation. The implication defining Represents
allows the encoding to be partial. A proof that the final word is present
also checks presence at every lookup contributing to it. -/
open Finset
open scoped Classical
noncomputable section
namespace Rota.Six.Bits

variable {K : Type*} [Field K] {α : Type*}

def decode (c : α → ℕ) (v : α → K) (i : ℕ) :=
  if h : ∃ a, c a = i then v h.choose else 0

theorem decode_code (c : α → ℕ) (v : α → K)
    (h : ∀ a b, c a = c b → v a = v b) (a : α) :
    decode c v (c a) = v a := by
  have ha : ∃ b, c b = c a := ⟨a,rfl⟩
  rw [decode,dif_pos ha]
  exact h _ _ ha.choose_spec

def evaluate (d : ℕ → K) (n : ℕ) :=
  ∑ i ∈ range 8191, if n.testBit i then d (readKey i) else 0

def Represents (d : ℕ → K) (m : Option ℕ) (a : K) :=
  ∀ n, m = some n → evaluate d n = a

theorem eval_xor (h2 : (2 : K) = 0) (d : ℕ → K) (m n : ℕ) :
    evaluate d (m ^^^ n) = evaluate d m + evaluate d n := by
  have twice (x : K) : x + x = 0 := by rw [← two_mul, h2, zero_mul]
  rw [evaluate, evaluate, evaluate, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Nat.testBit_xor]
  cases m.testBit i <;> cases n.testBit i <;> simp [twice]

variable {d : ℕ → K} {a b : K} {m n : Option ℕ}

lemma rep_zero (d : ℕ → K) : Represents d (some 0) 0 := by
  rintro k hk
  obtain rfl := Option.some.inj hk
  simp [evaluate]

lemma rep_bit (d : ℕ → K) (c : ℕ) : Represents d (bit c) (d c) := by
  intro k hk
  simp only [bit] at hk
  split at hk
  · rename_i hi
    obtain rfl := Option.some.inj hk
    have hh : index c < 8191 := Nat.mod_lt _ (by decide)
    simp only [evaluate,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq,
      sum_ite_eq,mem_range,if_pos hh,hi]
  contradiction

lemma rep_decoded (c : α → ℕ) (v : α → K)
    (h : ∀ x y, c x = c y → v x = v y) (x : α) :
    Represents (decode c v) (bit (c x)) (v x) := by
  have hh := rep_bit (decode c v) (c x)
  rwa [decode_code c v h] at hh

lemma Represents.unique (h : Represents d m a) (g : Represents d n b)
    (e : m = n) (ok : n.isSome) : a = b := by
  subst m
  cases n with
  | none => contradiction
  | some k => exact (h k rfl).symm.trans (g k rfl)

lemma Represents.add (h : Represents d m a) (g : Represents d n b) (h2 : (2 : K) = 0) :
    Represents d (mix m n) (a + b) := by
  intro k hk
  cases m <;> cases n <;> simp only [mix] at hk <;> try contradiction
  obtain rfl := Option.some.inj hk
  rw [eval_xor h2,h _ rfl,g _ rfl]

lemma rep_fold (h2 : (2 : K) = 0) (l : List α) (f : α → Option ℕ) (v : α → K)
    (h : ∀ x ∈ l, Represents d (f x) (v x)) :
    Represents d (fold l f) (sumL l v) := by
  induction l with
  | nil => exact rep_zero _
  | cons x l ih =>
    rw [sumL_cons]
    exact (h _ List.mem_cons_self).add (ih (fun y hy => h y (List.mem_cons_of_mem _ hy))) h2

end Rota.Six.Bits
