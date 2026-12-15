import Arithmetic.Rank.Comparisons.RankLoopIntertwine

/-! The shift and the reader act explicitly on a single slot. -/
namespace RankLoop
noncomputable section
open scoped Matrix
variable {K : Type*} [Field K] {W Y : Type} [Fintype W] [Fintype Y]
  [DecidableEq W] [DecidableEq Y]

def point (j : Fin 5) (z : W ⊕ Y → K) : Slots W Y → K :=
  fun a => if j = a.1 then z a.2 else 0

def left (z : W ⊕ Y → K) : W ⊕ Y → K :=
  Sum.elim (fun w => z (.inl w)) (fun _ => 0)

def applyArrow (B : Matrix Y W K) (z : W ⊕ Y → K) : W ⊕ Y → K :=
  Sum.elim (fun _ => 0) (fun y => ∑ w, B y w * z (.inl w))

variable (B : Fin 3 → Matrix Y W K) (z : W ⊕ Y → K)

theorem shift_row (p : Slots W Y → K) (b : W ⊕ Y) (j : Fin 4) :
    (shift *ᵥ p) (j.castSucc,b) = p (j.succ,b) := by
  have he (a : Slots W Y) : j.castSucc.val + 1 = a.1.val ∧ b = a.2 ↔ (j.succ,b) = a := by
    simp [Prod.ext_iff,Fin.ext_iff]
  simp only [Matrix.mulVec,dotProduct,shift,Matrix.of_apply,he]
  simp

theorem shift_point_zero : shift *ᵥ point 0 z = 0 := by
  ext ⟨a,b⟩
  simp [shift,Matrix.mulVec,dotProduct,point,Fintype.sum_prod_type,ite_mul,mul_ite]

theorem shift_point (j : Fin 4) : shift *ᵥ point j.succ z = point j.castSucc z := by
  ext ⟨a,b|c⟩ <;>
    simp [shift,Matrix.mulVec,dotProduct,point,Fintype.sum_prod_type,ite_mul,mul_ite,
      ite_and,Finset.sum_ite_irrel] <;> simp [Fin.ext_iff,eq_comm]

theorem read_point_zero : read B *ᵥ point 0 z = point 4 z := by
  ext ⟨a,b|c⟩ <;>
    simp [read,Matrix.mulVec,dotProduct,point,Fintype.sum_prod_type,mul_ite,eq_comm,
      ite_and,Finset.sum_ite_irrel]

theorem read_point_one : read B *ᵥ point 1 z = point 0 (left z) := by
  ext ⟨a,b|c⟩ <;>
    simp [read,Matrix.mulVec,dotProduct,point,Fintype.sum_prod_type,mul_ite,
      Fintype.sum_sum_type,left,eq_comm,ite_and,Finset.sum_ite_irrel]

theorem read_point_tail (i : Fin 3) :
    read B *ᵥ point (tail i) z = point 0 (applyArrow (B i) z) := by
  ext ⟨a,b|c⟩ <;>
    simp [read,Matrix.mulVec,dotProduct,point,Fintype.sum_prod_type,mul_ite,
      Fintype.sum_sum_type,applyArrow,ite_mul,Finset.sum_ite_irrel,eq_comm,
      (tail_ne_zero i).symm,(tail_ne_one i).symm]

theorem valid_diagonal {t : K} {p : Track (Slots W Y) K} {q : Fin 3 → Track (Slots W Y) K}
    (h : Valid (embed B) t p q) (j : Fin 5) :
    p j = point j (fun b => p 0 (0,b)) := by
  let z := fun b => p 0 (0,b)
  have hz : p 0 = point 0 z := by
    funext ⟨j,b⟩
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · rw [← shift_row (p 0) b k]
      have he : shift *ᵥ p 0 = 0 := h.1
      rw [he]
      simp [point,(Fin.succ_ne_zero k).symm]
  have h4 : p 4 = point 4 z := by
    rw [← h.2.2.1,hz,embed_one,read_point_zero]
  have step (k : Fin 4) (hh : p k.succ = point k.succ z) :
      p k.castSucc = point k.castSucc z := by
    rw [← h.2.1 k,hh,embed_zero,shift_point]
  have h3 := step 3 h4
  have h2 := step 2 h3
  have h1 := step 1 h2
  fin_cases j
  · exact hz
  · exact h1
  · exact h2
  · exact h3
  · exact h4

end
end RankLoop
