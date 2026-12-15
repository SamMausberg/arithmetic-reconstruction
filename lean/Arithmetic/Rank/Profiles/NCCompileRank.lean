import Arithmetic.Rank.Profiles.NCCompileLower
import Arithmetic.Rank.Profiles.NCCoordinates

/-!
The compiler preserves polynomial matrix rank by charging the sum of the
ranks of selected outputs. There is no change of block size in either
direction. The outputs in an exact lift are coordinate projections.
-/

namespace NCPoly
open Module RankGap.Transfer
noncomputable section
open scoped Classical

variable {ι σ τ R K : Type*} [Fintype σ] [Fintype τ] (F : Matrix σ τ (Expr ι))

section Assignment
variable [Ring R] (X : ι → R) (A : σ → σ → R) (B : σ → τ → R) (E : σ → R)

def liftAssignment : Var F → R
  | .input a => X a
  | .wire p => eval X p.val
  | .left i r => A i r
  | .right r j => B r j
  | .middle r j => E r * B r j
  | .out r => E r

theorem lift_wire {p : Expr ι} (hp : p ∈ nodes F) :
    atWire F (liftAssignment F X A B E) p = eval X p := by
  rw [atWire_of_mem F _ hp]
  rfl

theorem lift_op {p : Expr ι} (hp : p ∈ nodes F) :
    operator F (liftAssignment F X A B E) p = eval X p := by
  cases p with
  | var a => rfl
  | nat n => rfl
  | neg a =>
    have ha : a ∈ nodes F := closed_nodes F hp (by simp [parts,self_part])
    rw [operator,lift_wire F X A B E ha]
    rfl
  | add a b =>
    have ha : a ∈ nodes F := closed_nodes F hp (by simp [parts,self_part])
    have hb : b ∈ nodes F := closed_nodes F hp (by simp [parts,self_part])
    rw [operator,lift_wire F X A B E ha,lift_wire F X A B E hb]
    rfl
  | mul a b =>
    have ha : a ∈ nodes F := closed_nodes F hp (by simp [parts,self_part])
    have hb : b ∈ nodes F := closed_nodes F hp (by simp [parts,self_part])
    rw [operator,lift_wire F X A B E ha,lift_wire F X A B E hb]
    rfl

theorem lift_solution (he : ∀ i, E i * E i = E i)
    (hf : ∀ i j, eval X (F i j) = ∑ r, A i r * (E r * B r j)) :
    (compile F).Sat (liftAssignment F X A B E) := by
  intro t
  cases t with
  | arithmetic p =>
    change eqValue (liftAssignment F X A B E) (arithmetic F p.val) = 0
    rw [arithmetic_value,lift_wire F X A B E p.property,lift_op F X A B E p.property,sub_self]
  | factor i j =>
    rw [factor_value,lift_wire F X A B E (output_node F i j),sub_eq_zero]
    exact hf i j
  | middle i j =>
    rw [middle_value,sub_eq_zero]
    rfl
  | idempotent i =>
    rw [idempotent_value,sub_eq_zero]
    exact he i

end Assignment

theorem compile_upper {N : ℕ} [Field K] (X : ι → Matrix (Fin N) (Fin N) K) :
    ∃ Y : Var F → End K (Fin N → K), (compile F).Sat Y ∧
      (∀ i, Y ((compile F).output i) * Y ((compile F).output i) = Y ((compile F).output i)) ∧
      (∃ m : σ → ℕ, (∀ i, m i ≤ N) ∧ ∀ i (x : Fin N → K) (b : Fin N),
        Y ((compile F).output i) x b = if b.val < m i then x b else 0) ∧
      ∑ i, rk (Y ((compile F).output i)) = NCPoly.rank F X := by
  let M := fun i j => eval (actions X) (F i j)
  obtain ⟨A,B,m,hm,hf,hq⟩ := block_factorization M
  let E i := cutoff K N (m i)
  let Y := liftAssignment F (actions X) A B E
  refine ⟨Y, lift_solution F (actions X) A B E (fun i => cutoff_square K N (m i)) hf,
    fun i => cutoff_square K N (m i), ⟨m,hm,fun _ _ _ => rfl⟩,?_⟩
  rw [block_eval_rank]
  exact hq

end
end NCPoly
