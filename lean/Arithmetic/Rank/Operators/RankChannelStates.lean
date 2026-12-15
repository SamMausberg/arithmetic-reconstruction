import Arithmetic.Rank.Operators.RankChannelOff

/-!
The sharp off-diagonal witnesses are differences of density matrices
with identical ancilla marginals. The signal pair is given by the two
graph subspaces of Y and -Y with the same positive weight.
-/
namespace RankChannel
open RankLinear
open scoped Matrix ComplexOrder
noncomputable section
open Classical
variable {I β : Type*}

def State [Fintype I] (X : Mat I) : Prop := X.PosSemidef ∧ X.trace = 1
def Marginal [Fintype I] (P Q : Mat (I × β)) : Prop :=
  ∀ u v, ∑ i : I, P (i,u) (i,v) = ∑ i : I, Q (i,u) (i,v)

def Pair [Fintype I] [Fintype β] (X : Mat (I × β)) : Prop :=
  ∃ P Q, State P ∧ State Q ∧ Marginal P Q ∧ X = P-Q

def stack (Y : Mat (I × β)) : Matrix (Two I × β) (I × β) ℂ :=
  Matrix.of fun p q => match p.1 with
    | .inl i => Y (i,p.2) q
    | .inr i => if (i,p.2) = q then 1 else 0

variable [Fintype I] [Fintype β]
def gram (Y : Mat (I × β)) : Double I β := stack Y * (stack Y)ᴴ

theorem gram_pos (Y : Mat (I × β)) : (gram Y).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

theorem gram_right (Y : Mat (I × β)) (i : I) (u : β) :
    gram Y (.inr i,u) (.inr i,u) = 1 := by
  simp [gram,Matrix.mul_apply,stack]

theorem gram_diff (Y : Mat (I × β)) : gram Y - gram (-Y) = (2:ℂ) • off Y Y := by
  ext i j
  rcases i with ⟨i|i,u⟩ <;> rcases j with ⟨j|j,v⟩ <;>
    simp [gram,Matrix.mul_apply,stack,ite_mul,mul_ite,off] <;> ring

theorem trace_equal (Y : Mat (I × β)) : (gram Y).trace = (gram (-Y)).trace := by
  rw [← sub_eq_zero,← Matrix.trace_sub,gram_diff,Matrix.trace_smul]
  have h : (off Y Y).trace = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨i|i,u⟩ _ <;> rfl
  rw [h,smul_zero]

theorem trace_positive (Y : Mat (I × β)) (hy : 0 < Y.rank) : 0 < (gram Y).trace := by
  obtain ⟨⟨i,u⟩⟩ := Fintype.card_pos_iff.mp (hy.trans_le Y.rank_le_card_width)
  refine lt_of_le_of_ne (gram_pos Y).trace_nonneg ?_
  intro he
  have h := gram_right Y i u
  rw [(gram_pos Y).trace_eq_zero_iff.mp he.symm,Matrix.zero_apply] at h
  exact zero_ne_one h

theorem signal_pair (Y : Mat (I × β)) (hy : 0 < Y.rank) :
    ∃ a : ℂ, a ≠ 0 ∧ Pair (a • off Y Y) := by
  have ht := trace_positive Y hy
  let s := (gram Y).trace⁻¹
  have hs : 0 < s := inv_pos.mpr ht
  refine ⟨s * 2,mul_ne_zero hs.ne' (by norm_num),
    s • gram Y,s • gram (-Y),⟨(gram_pos _).smul hs.le,?_⟩,
    ⟨(gram_pos _).smul hs.le,?_⟩,?_,?_⟩
  · rw [Matrix.trace_smul,smul_eq_mul]
    exact inv_mul_cancel₀ ht.ne'
  · rw [Matrix.trace_smul,smul_eq_mul,← trace_equal]
    exact inv_mul_cancel₀ ht.ne'
  · intro u v
    apply Finset.sum_congr rfl
    intro i _
    have h := congrArg (fun M : Double I β => M (i,u) (i,v)) (gram_diff Y)
    have he : gram Y (i,u) (i,v) = gram (-Y) (i,u) (i,v) := by
      apply sub_eq_zero.mp
      cases i <;> simpa [off] using h
    exact congrArg (s • ·) he
  · rw [← smul_sub,gram_diff,smul_smul]

end
end RankChannel
