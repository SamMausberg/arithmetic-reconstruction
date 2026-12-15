import Arithmetic.Rank.Comparisons.RankLoopPullback

/-! Reading the three words on an encoded representation. -/
namespace RankLoop
variable {K : Type*} [Field K] {U V : Type} [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V]
  (A : Fin 3 → Matrix V U K)

theorem fourth (M : Matrix (Slots U V) (Slots U V) K) (a : Slots U V) (b : U ⊕ V) :
    (M * (shift : Matrix (Slots U V) (Slots U V) K) ^ 4) a (4,b) = M a (0,b) := by
  change (M * (shift : Matrix (Slots U V) (Slots U V) K) ^ (3 + 1)) a ((3 : Fin 4).succ,b) = _
  rw [pow_succ,←Matrix.mul_assoc,shift_tail]
  change (M * (shift : Matrix (Slots U V) (Slots U V) K) ^ (2 + 1)) a ((2 : Fin 4).succ,b) = _
  rw [pow_succ,←Matrix.mul_assoc,shift_tail]
  change (M * (shift : Matrix (Slots U V) (Slots U V) K) ^ (1 + 1)) a ((1 : Fin 4).succ,b) = _
  rw [pow_succ,←Matrix.mul_assoc,shift_tail]
  change (M * (shift : Matrix (Slots U V) (Slots U V) K) ^ 1) a ((0 : Fin 4).succ,b) = _
  rw [pow_one,shift_tail]
  rfl

theorem tail_lookup (i : Fin 3) (a : Slots U V) (b : U ⊕ V) :
    (read A * (shift : Matrix (Slots U V) (Slots U V) K) ^ (2-i.val)) a (4,b) = read A a (tail i,b) := by
  fin_cases i
  · change (read A * (shift : Matrix (Slots U V) (Slots U V) K) ^ (1+1)) a ((3 : Fin 4).succ,b) = _
    rw [pow_succ,←Matrix.mul_assoc,shift_tail]
    change (read A * (shift : Matrix (Slots U V) (Slots U V) K) ^ 1) a ((2 : Fin 4).succ,b) = _
    rw [pow_one,shift_tail]; rfl
  · change (read A * (shift : Matrix (Slots U V) (Slots U V) K) ^ 1) a ((3 : Fin 4).succ,b) = _
    rw [pow_one,shift_tail]; rfl
  · change (read A * (shift : Matrix (Slots U V) (Slots U V) K) ^ 0) a (4,b) = _
    rw [pow_zero,Matrix.mul_one]; rfl

theorem inactive (M : Matrix (Slots U V) (Slots U V) K) (a : Slots U V)
    (b : U ⊕ V) (j : Fin 5) (hj : j ≠ 0) : (M * (shift : Matrix (Slots U V) (Slots U V) K) ^ 4 * read A) a (j,b) = 0 := by
  have hz (c : U ⊕ V) : (M * (shift : Matrix (Slots U V) (Slots U V) K) ^ 4) a (0,c) = 0 := by
    rw [pow_succ _ 3,←Matrix.mul_assoc,shift_first]
  rcases slots_cases j with h|h|⟨i,h⟩
  · contradiction
  · subst j
    rcases b with u|v
    · rw [read_one_l,hz]
    · rw [read_one_r]
  · subst j
    rcases b with u|v
    · rw [read_tail_l]
      simp [weighted,col,Finset.sum_apply,hz]
    · rw [read_tail_r]

theorem pull_embed (i : Fin 3) (a b : Slots U V) :
    pull (embed A) i a b =
    if a.1 = 0 ∧ b.1 = 0 then Matrix.fromBlocks 0 0 (A i) 0 a.2 b.2 else 0 := by
  rcases b with ⟨j,b⟩
  simp only [pull,embed_one,embed_zero]
  by_cases hj : j = 0
  · subst j
    rw [read_first,fourth,read_first,tail_lookup]
    rcases a with ⟨x,u|v⟩ <;> rcases b with w|y <;> simp [read]
  · rw [inactive _ _ _ _ _ hj]
    simp [hj]

end RankLoop
