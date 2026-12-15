import Arithmetic.Rank.Comparisons.RankModBasic

/-! A simultaneous polynomial pullback for the modular group. -/
namespace RankMod
open RankLoop
variable {R : Type*} [Ring R] {D E T : Type} [Fintype D] [Fintype E]
  [DecidableEq D] [DecidableEq E] [Fintype T] [DecidableEq T]

def pull (X : Pair D R) (i : Fin 3) := RankLoop.pull (unpack X) i * lead X

theorem lead_intertwine {M : Pair D R} {N : Pair E R} {p : Matrix E D R}
    (h : ∀ i, p * M i = N i * p) :
    p * lead M = lead N * p := by
  have hs : p * (M 1 - 1) = (N 1 - 1) * p := by simp [Matrix.mul_sub,Matrix.sub_mul,h]
  have hg : p * M 0 ^ 2 = N 0 ^ 2 * p := by
    rw [pow_two,pow_two,←Matrix.mul_assoc,h,Matrix.mul_assoc,h,Matrix.mul_assoc]
  rw [lead,lead,←Matrix.mul_assoc,hs,Matrix.mul_assoc,hg,Matrix.mul_assoc]

theorem unpack_intertwine {M : Pair D R} {N : Pair E R} {p : Matrix E D R}
    (h : ∀ i, p * M i = N i * p) (i : Fin 2) :
    p * unpack M i = unpack N i * p := by
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · simp [Matrix.mul_sub,Matrix.sub_mul,lead_intertwine h]
  · have hs : p * (M 1 - 1) = (N 1 - 1) * p := by simp [Matrix.mul_sub,Matrix.sub_mul,h]
    rw [unpack_one,unpack_one,←Matrix.mul_assoc,hs,Matrix.mul_assoc,h,Matrix.mul_assoc]

theorem pull_intertwine {M : Pair D R} {N : Pair E R} {p : Matrix E D R}
    (h : ∀ i, p * M i = N i * p) (i : Fin 3) :
    p * pull M i = pull N i * p := by
  rw [pull,pull,←Matrix.mul_assoc,RankLoop.pull_intertwine (unpack_intertwine h),
    Matrix.mul_assoc,lead_intertwine h,Matrix.mul_assoc]

omit [Fintype D] [Fintype E] in
theorem sub_one (A : Matrix D D R) (B : Matrix E E R) :
    Matrix.fromBlocks A 0 0 B - 1 = Matrix.fromBlocks (A-1) 0 0 (B-1) := by
  ext (a|a) (b|b) <;> simp [Matrix.one_apply]

theorem pull_direct (M : Pair D R) (N : Pair E R) (i : Fin 3) :
    pull (fun j => Matrix.fromBlocks (M j) 0 0 (N j)) i =
      Matrix.fromBlocks (pull M i) 0 0 (pull N i) := by
  have hl : lead (fun j => Matrix.fromBlocks (M j) 0 0 (N j)) =
      Matrix.fromBlocks (lead M) 0 0 (lead N) := by
    simp [lead,pow_two,sub_one,Matrix.fromBlocks_multiply]
  have hu : unpack (fun j => Matrix.fromBlocks (M j) 0 0 (N j)) =
      (fun j => Matrix.fromBlocks (unpack M j) 0 0 (unpack N j)) := by
    funext j
    rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
    · simp [hl,sub_one]
    · simp [sub_one,Matrix.fromBlocks_multiply]
  simp [pull,hl,hu,RankLoop.pull_direct,Matrix.fromBlocks_multiply]

theorem pull_copies (M : Pair D R) (i : Fin 3) :
    pull (fun j => Matrix.blockDiagonal (fun _ : T => M j)) i =
      Matrix.blockDiagonal (fun _ : T => pull M i) := by
  have hs (A : Matrix D D R) : Matrix.blockDiagonal (fun _ : T => A) - 1 =
      Matrix.blockDiagonal (fun _ : T => A-1) := by
    rw [← Matrix.blockDiagonal_one (m := D) (o := T),←Matrix.blockDiagonal_sub]
    rfl
  have hl : lead (fun j => Matrix.blockDiagonal (fun _ : T => M j)) =
      Matrix.blockDiagonal (fun _ : T => lead M) := by
    simp only [lead,hs,←Matrix.blockDiagonal_pow,←Matrix.blockDiagonal_mul,Pi.pow_apply]
  have hu : unpack (fun j => Matrix.blockDiagonal (fun _ : T => M j)) =
      (fun j => Matrix.blockDiagonal (fun _ : T => unpack M j)) := by
    funext j
    rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
    · simp only [unpack_zero,hl,hs]
    · simp only [unpack_one,hs,← Matrix.blockDiagonal_mul]
  simp only [pull,hl,hu,RankLoop.pull_copies,← Matrix.blockDiagonal_mul]

end RankMod
