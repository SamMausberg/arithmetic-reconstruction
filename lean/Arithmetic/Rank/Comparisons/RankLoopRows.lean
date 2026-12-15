import Arithmetic.Rank.Comparisons.RankLoopBasic

/-! Intertwiner equations read column by column. -/
namespace RankLoop
noncomputable section
open scoped Matrix
variable {K : Type*} [Field K] {U V Y : Type} [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V] [Fintype Y]

abbrev Track (Y : Type) (K : Type*) := Fin 5 → Y → K

def Valid (X : Pair Y K) (t : K) (p : Track Y K) (q : Fin 3 → Track Y K) : Prop :=
  X 0 *ᵥ p 0 = 0 ∧
  (∀ j : Fin 4, X 0 *ᵥ p j.succ = p j.castSucc) ∧
  X 1 *ᵥ p 0 = p 4 ∧ X 1 *ᵥ p 1 = t • p 0 ∧
  ∀ i, X 1 *ᵥ p (tail i) = q i 0

def col (M : Matrix Y (Slots U V) K) (u : U ⊕ V) : Track Y K :=
  fun j y => M y (j,u)

def weighted (A : Fin 3 → Matrix V U K) (q : V → Track Y K)
    (u : U) (i : Fin 3) : Track Y K :=
  ∑ v, A i v u • q v

variable (A : Fin 3 → Matrix V U K) (M : Matrix Y (Slots U V) K) (y : Y) (b : U ⊕ V)

omit [Fintype Y] in
theorem shift_first : (M * (shift : Matrix (Slots U V) (Slots U V) K)) y (0,b) = 0 := by
  simp [shift,Matrix.mul_apply]

omit [Fintype Y] in
theorem shift_tail (j : Fin 4) :
    (M * (shift : Matrix (Slots U V) (Slots U V) K)) y (j.succ,b) =
      M y (j.castSucc,b) := by
  have he (a : Slots U V) : a.1.val = j.val ∧ a.2 = b ↔ a = (j.castSucc,b) := by
    simp [Prod.ext_iff,Fin.ext_iff]
  simp [shift,Matrix.mul_apply,he]

omit [Fintype Y] in
theorem read_first : (M * read A) y (0,b) = M y (4,b) := by
  simp [read,Matrix.mul_apply]

omit [Fintype Y] in
theorem read_one_l (u : U) : (M * read A) y (1,.inl u) = M y (0,.inl u) := by
  simp [read,Matrix.mul_apply]

omit [Fintype Y] in
theorem read_one_r (v : V) : (M * read A) y (1,.inr v) = 0 := by
  simp [read,Matrix.mul_apply]

omit [Fintype Y] in
theorem read_tail_l (u : U) (i : Fin 3) : (M * read A) y (tail i,.inl u) =
    weighted A (fun v => col M (.inr v)) u i 0 y := by
  simp [read,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_sum_type,
    weighted,col,Finset.sum_apply,mul_comm]

omit [Fintype Y] in
theorem read_tail_r (v : V) (i : Fin 3) : (M * read A) y (tail i,.inr v) = 0 := by
  simp [read,Matrix.mul_apply]

end
end RankLoop
