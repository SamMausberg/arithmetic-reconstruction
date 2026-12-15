import Arithmetic.Arrangements.Orbits.CommuteOrder
import Arithmetic.Arrangements.Orbits.CommuteRecovery
import Mathlib.Algebra.CharP.Lemmas

/-! A unipotent variant over every characteristic. In positive
characteristic one gets two commuting finite-order generators. -/
noncomputable section
namespace Orbit.Radical
open Virtual RankLoop
variable {R D : Type} [Ring R] [DecidableEq D]
def up (M : Pair D R) : Pair D R := fun i => M i + 1
def down (M : Pair D R) : Pair D R := fun i => M i - 1

@[simp] theorem down_up (M : Pair D R) : down (up M) = M := by
  funext i; simp [down,up]

def upRecovery : Recovery where
  pull X := pull (down X)
  map f M i := by
    simp only [pull,down,←RingHom.mapMatrix_apply,map_mul,map_sub,map_one]
  commute := by
    intro R D _ _ _ M N p h i
    have he (j : Fin 2) : p * down M j = down N j * p := by
      simp [down,Matrix.mul_sub,Matrix.sub_mul,h j]
    rw [pull,pull,←Matrix.mul_assoc,he,Matrix.mul_assoc,he,Matrix.mul_assoc]
  add M N i := by simp [pull,down,plus,RankMod.sub_one,Matrix.fromBlocks_multiply]
  power := by
    intro R D _ _ _ M k i
    have hs (A : Matrix D D R) :
        Matrix.blockDiagonal (fun _ : Fin k => A) - 1 =
          Matrix.blockDiagonal (fun _ : Fin k => A-1) := by
      rw [← Matrix.blockDiagonal_one (m := D) (o := Fin k),←Matrix.blockDiagonal_sub]; rfl
    simp only [pull,down,copies,hs,← Matrix.blockDiagonal_mul]

variable {K : Type} [Field K] [Fintype D]

theorem cast_up (K : Type) [Field K] (A : Pair D ℤ) :
    RankHom.cast K (up A) = up (RankHom.cast K A) := by
  funext i
  simp only [up,RankHom.cast,←RingHom.mapMatrix_apply,map_add,map_one]

theorem translated {M N : Pair D K} (h : Order M N) : Order (up M) (up N) := by
  intro n X
  have he (A : Pair D K) : Hom (up A) X = Hom A (down X) := by
    ext p
    simp only [RankLoop.mem_hom,up,down,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,
      Matrix.sub_mul,eq_sub_iff_add_eq]
  rw [he,he]
  exact h _ _

theorem abelian {M : Pair D R} (h : ∀ i j, M i * M j = M j * M i) (i j : Fin 2) :
    up M i * up M j = up M j * up M i := by
  simp [up,Matrix.mul_add,Matrix.add_mul,h i j,add_assoc,add_comm,add_left_comm]

theorem finite_order {M : Pair D K} (h : ∀ i j l, M i * M j * M l = 0)
    (p m : ℕ) [Fact p.Prime] [CharP K p] (hm : 3 ≤ p^m) (i : Fin 2) :
    up M i ^ (p ^ m) = 1 := by
  cases isEmpty_or_nonempty D with
  | inl hD => exact Subsingleton.elim _ _
  | inr hD =>
    haveI : CharP (Matrix D D K) p := CharP.of_ringHom_of_ne_zero
      (algebraMap K (Matrix D D K)) p (Fact.out : p.Prime).ne_zero
    have hz : M i ^ 3 = 0 := by rw [pow_succ,pow_two,h]
    rw [up,add_pow_char_pow_of_commute _ _ (Commute.one_right _),
      pow_eq_zero_of_le hm hz,one_pow,zero_add]

end Orbit.Radical
