import Arithmetic.Rank.Comparisons.RankModPullback
import Mathlib.RingTheory.Nilpotent.Basic

/-!
The leading column is a copy of the initial representation. A fixed
change at the source corrects the extra columns of all three words.
-/
namespace RankMod
open RankLoop
variable {K : Type*} [Field K] {D : Type} [Fintype D] [DecidableEq D]

def inj : Matrix (Triple D) D K := col 1 0 0

theorem inj_intertwine (M : Pair D K) (j : Fin 2) :
    inj * M j = unpack (encode M) j * inj := by
  rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
  · simp [inj,unpack_fst,col_mul,mul_col,-unpack_zero]
  · simp [inj,unpack_snd,col_mul,mul_col,-unpack_one]

def adjust (M : Pair D K) (L : Matrix D D K) :
    Matrix (Triple D) (Triple D) K := box L (-(L*(-1-1))) (-(L*M 1)) 0 1 0 0 0 1

def undo (M : Pair D K) : Matrix (Triple D) (Triple D) K :=
  box (1+M 0) (-1-1) (M 1) 0 1 0 0 0 1

theorem correct {M : Pair D K} {L : Matrix D D K} (h : (1+M 0)*L = 1) :
    undo M * adjust M L = 1 := by
  simp only [undo,adjust,box_mul,Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_one,Matrix.one_mul,
    Matrix.mul_neg,add_zero,zero_add,←Matrix.mul_assoc,h,neg_add_cancel,neg_zero,box_one]

theorem projected {M : Pair D K} {L : Matrix D D K} (h : (1+M 0)*L = 1) :
    lead (encode M) * adjust M L = inj * (line 1 0 0 : Matrix D (Triple D) K) := by
  simp only [lead_encode,adjust,box_mul,Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_one,
    Matrix.one_mul,Matrix.mul_neg,add_zero,zero_add,←Matrix.mul_assoc,h,neg_add_cancel]
  simp [inj,box,col,line]
  ext (x|x) (y|y) <;> rfl

theorem pull_encode (M : Pair D K) (h : IsUnit (1+M 0)) :
    ∃ S T : Matrix (Triple D) (Triple D) K, S*T = 1 ∧ T*S = 1 ∧
      ∀ i : Fin 3, pull (encode M) i * S = Matrix.fromBlocks (RankLoop.pull M i) 0 0 0 := by
  obtain ⟨L,hL⟩ := h
  let V := (↑L⁻¹ : Matrix D D K)
  have hv : (1+M 0)*V = 1 := by rw [←hL]; exact L.val_inv
  refine ⟨adjust M V,undo M,Matrix.mul_eq_one_comm.mp (correct hv),correct hv,?_⟩
  intro i
  rw [pull,Matrix.mul_assoc,projected hv,←Matrix.mul_assoc,
    ←RankLoop.pull_intertwine (inj_intertwine M),Matrix.mul_assoc]
  simp [inj,col,line]
  ext (x|x) (y|y) <;> rfl

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

theorem shift_nilpotent : (shift : Matrix (Slots U V) (Slots U V) K) ^ 5 = 0 := by
  have hh (k : ℕ) (a : Slots U V) (b : U ⊕ V) (j : Fin 5) (hj : j.val < k) :
      ((shift : Matrix (Slots U V) (Slots U V) K) ^ k) a (j,b) = 0 := by
    induction k generalizing j with
    | zero => omega
    | succ k ih =>
      rw [pow_succ]
      revert hj
      refine Fin.cases ?_ (fun m => ?_) j
      · intro _
        rw [shift_first]
      · intro hm
        rw [shift_tail,ih m.castSucc (Nat.lt_of_succ_lt_succ hm)]
  ext a ⟨j,b⟩
  exact hh 5 a b j j.isLt

theorem unit_embed (A : Fin 3 → Matrix V U K) : IsUnit (1 + embed A 0) :=
  IsNilpotent.isUnit_one_add ⟨5,shift_nilpotent⟩

end RankMod
