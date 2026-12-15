import Arithmetic.Rank.Comparisons.RankLoopOrder

/-!
The inverse on the active corner is given by three words in the two
matrices. Word evaluation is natural for intertwiners, direct sums
and amplification. There is no assumption on common stabilizers.
-/
namespace RankLoop
variable {R : Type*} [Semiring R] {D E T : Type} [Fintype D] [Fintype E]
  [DecidableEq D] [DecidableEq E] [Fintype T] [DecidableEq T]

def pull (M : Pair D R) (i : Fin 3) : Matrix D D R :=
  M 1 * (M 0)^(2-i.val) * M 1 * (M 0)^4 * M 1

theorem pull_intertwine {M : Pair D R} {N : Pair E R} {p : Matrix E D R}
    (h : ∀ i, p * M i = N i * p) (i : Fin 3) :
    p * pull M i = pull N i * p := by
  have hp (k : ℕ) : p * M 0 ^ k = N 0 ^ k * p := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,pow_succ,←Matrix.mul_assoc,ih,Matrix.mul_assoc,
        h,Matrix.mul_assoc]
  rw [pull,pull,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,h,Matrix.mul_assoc (N 1),hp,← Matrix.mul_assoc,
    Matrix.mul_assoc _ p,h,← Matrix.mul_assoc,Matrix.mul_assoc _ p,hp,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ p,h,← Matrix.mul_assoc]

theorem pull_direct (M : Pair D R) (N : Pair E R) (i : Fin 3) :
    pull (fun j => Matrix.fromBlocks (M j) 0 0 (N j)) i =
      Matrix.fromBlocks (pull M i) 0 0 (pull N i) := by
  have hp (k : ℕ) : Matrix.fromBlocks (M 0) 0 0 (N 0) ^ k =
      Matrix.fromBlocks (M 0 ^ k) 0 0 (N 0 ^ k) := by
    induction k with
    | zero => simp [Matrix.fromBlocks_one]
    | succ k ih => simp [pow_succ,ih,Matrix.fromBlocks_multiply]
  simp [pull,hp,Matrix.fromBlocks_multiply]

theorem pull_copies (M : Pair D R) (i : Fin 3) :
    pull (fun j => Matrix.blockDiagonal (fun _ : T => M j)) i =
      Matrix.blockDiagonal (fun _ : T => pull M i) := by
  simp only [pull,← Matrix.blockDiagonal_pow,← Matrix.blockDiagonal_mul,Pi.pow_apply]

end RankLoop
