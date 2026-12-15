import Arithmetic.Bases.FinalRow.RotaFourMasks

/-!
# Interpreting a parity vector

The bit at 210 c + d represents the product of the two quadratic minors
indexed by c and d. In characteristic two, exclusive-or exactly models
addition of these expressions.
-/
open Matrix Finset
open scoped Classical

noncomputable section
namespace Rota.Field4.Binary

variable {K : Type*} [Field K]

def eval (X Y : Mat K) (n : ℕ) : K :=
  ∑ i ∈ range 44100, if n.testBit i then minor X (i / 210) * minor Y (i % 210) else 0

theorem eval_zero (X Y : Mat K) : eval X Y 0 = 0 := by
  simp [eval]

theorem bit_value (X Y : Mat K) {c d : ℕ} (hc : c < 210) (hd : d < 210) :
    eval X Y (1 <<< (c * 210 + d)) = minor X c * minor Y d := by
  simp only [eval, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq, sum_ite_eq,
    mem_range]
  rw [if_pos (by omega : c * 210 + d < 44100)]
  rw [show (c * 210 + d) / 210 = c by omega, show (c * 210 + d) % 210 = d by omega]

theorem eval_mark (h2 : (2 : K) = 0) (X Y : Mat K) (b t : Block) :
    eval X Y (mark b t) = (quad X b.1 t.1).det * (quad Y b.2 t.2).det := by
  unfold mark
  dsimp only
  split
  · rename_i h
    rw [bit_value X Y h.1 h.2, minor_code h2, minor_code h2]
  rename_i h
  rw [eval_zero]
  by_contra hn
  have he := Ne.symm hn
  exact h ⟨code_valid (left_ne_zero_of_mul he), code_valid (right_ne_zero_of_mul he)⟩

theorem eval_xor (h2 : (2 : K) = 0) (X Y : Mat K) (m n : ℕ) :
    eval X Y (m ^^^ n) = eval X Y m + eval X Y n := by
  have twice (x : K) : x + x = 0 := by rw [← two_mul, h2, zero_mul]
  rw [eval, eval, eval, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Nat.testBit_xor]
  cases m.testBit i <;> cases n.testBit i <;> simp [twice]

theorem eval_xorL {α : Type*} (h2 : (2 : K) = 0) (X Y : Mat K) (l : List α) (f : α → ℕ) :
    eval X Y (xorL l f) = (l.map (fun a ↦ eval X Y (f a))).sum := by
  induction l with
  | nil => exact eval_zero _ _
  | cons a l ih =>
    change eval X Y (f a ^^^ xorL l f) = _
    rw [eval_xor h2, ih, List.map_cons, List.sum_cons]

theorem eval_cert (h2 : (2 : K) = 0) (X Y : Mat K) (G F : List Block) :
    eval X Y (cert G F) =
      (G.map (fun b ↦ (F.map (fun t ↦ (quad X b.1 t.1).det * (quad Y b.2 t.2).det)).sum)).sum := by
  simp only [cert, eval_xorL h2, eval_mark h2]

def square (h2 : (2 : K) = 0) : K →+* K where
  toFun x := x^2
  map_one' := one_pow _
  map_zero' := zero_pow (by decide)
  map_mul' := fun _ _ ↦ mul_pow _ _ _
  map_add' := fun x y ↦ by rw [add_sq, h2, zero_mul, zero_mul, add_zero]

theorem square_det (h2 : (2 : K) = 0) (X : Mat K) : (quad X id id).det = X.det ^ 2 := by
  have he : quad X id id = (square h2).mapMatrix X := by
    ext i j
    exact (pow_two (X i j)).symm
  rw [he, ← RingHom.map_det]
  rfl

theorem target (h2 : (2 : K) = 0) (X Y : Mat K) :
    eval X Y (mark (id, id) (id, id)) = X.det ^ 2 * Y.det ^ 2 := by
  rw [eval_mark h2]
  exact congrArg₂ (· * ·) (square_det h2 X) (square_det h2 Y)

end Rota.Field4.Binary
