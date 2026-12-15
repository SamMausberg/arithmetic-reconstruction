import Arithmetic.Rank.Profiles.NCCompile
import Arithmetic.Rank.Profiles.NCBlocks

/-!
Recover a substitution of the same block size. The constant counts every
node occurrence in each output tree and each block in the middle relation.
-/
namespace NCPoly
open Module RankGap.Transfer
noncomputable section
open scoped Classical

variable {ι σ τ K V : Type*}

def weight : Expr ι → ℕ
  | .var _ => 1
  | .nat _ => 1
  | .neg a => weight a + 1
  | .add a b => weight a + weight b + 1
  | .mul a b => weight a + weight b + 1

variable [Fintype σ] [Fintype τ] (F : Matrix σ τ (Expr ι))

def overhead : ℕ := ∑ i, ∑ j, (weight (F i j) + 1 + Fintype.card σ)

variable [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (Y : Var F → End K V) {d : ℕ} (h : (compile F).Approx Y d)
include h

omit [FiniteDimensional K V] in
theorem gate_near {p : Expr ι} (hp : p ∈ nodes F) :
    Near (atWire F Y p) (operator F Y p) d := by
  have hn := h (.arithmetic ⟨p,hp⟩)
  change rk (eqValue Y (arithmetic F p)) ≤ d at hn
  rw [arithmetic_value] at hn
  exact hn

theorem eval_near {p : Expr ι} (hp : p ∈ nodes F) :
    Near (eval (fun a => Y (.input a)) p) (atWire F Y p) (weight p * d) := by
  induction p with
  | var a =>
    rw [weight,one_mul]
    exact (gate_near F Y h hp).symm
  | nat n =>
    rw [weight,one_mul]
    exact (gate_near F Y h hp).symm
  | neg a ha =>
    have hm : a ∈ nodes F := closed_nodes F hp (by simp [parts,self_part])
    rw [weight,Nat.add_mul,one_mul]
    exact (ha hm).neg.trans (gate_near F Y h hp).symm
  | add a b ha hb =>
    have hm : a ∈ nodes F := closed_nodes F hp (by simp [parts,self_part])
    have hn : b ∈ nodes F := closed_nodes F hp (by simp [parts,self_part])
    rw [weight,Nat.add_mul,one_mul,Nat.add_mul]
    exact ((ha hm).add (hb hn)).trans (gate_near F Y h hp).symm
  | mul a b ha hb =>
    have hm : a ∈ nodes F := closed_nodes F hp (by simp [parts,self_part])
    have hn : b ∈ nodes F := closed_nodes F hp (by simp [parts,self_part])
    rw [weight,Nat.add_mul,one_mul,Nat.add_mul]
    exact ((ha hm).mul (hb hn)).trans (gate_near F Y h hp).symm

theorem middle_near (i : σ) (j : τ) :
    Near (∑ r, Y (.left i r) * Y (.middle r j))
      (∑ r, Y (.left i r) * (Y (.out r) * Y (.right r j))) (Fintype.card σ * d) := by
  unfold Near
  rw [← Finset.sum_sub_distrib]
  apply (rk_sum _ _).trans
  have he : Fintype.card σ * d = ∑ _r : σ, d := by simp
  rw [he]
  apply Finset.sum_le_sum
  intro r _
  have hm := h (.middle r j)
  rw [middle_value] at hm
  rw [← mul_sub]
  exact (rk_mul_right _ _).trans hm

theorem factor_near (i : σ) (j : τ) :
    Near (eval (fun a => Y (.input a)) (F i j))
      (∑ r, Y (.left i r) * (Y (.out r) * Y (.right r j)))
      ((weight (F i j) + 1 + Fintype.card σ) * d) := by
  have he := eval_near F Y h (output_node F i j)
  have hf := h (.factor i j)
  rw [factor_value] at hf
  rw [Nat.add_mul,Nat.add_mul,one_mul]
  exact (he.trans hf).trans (middle_near F Y h i j)

omit h in
def recover {β : Type*} [Fintype β] [DecidableEq β]
    (Y : Var F → End K (β → K)) : ι → Matrix β β K :=
  matrices fun a => Y (.input a)

omit h in
theorem compile_lower {β : Type*} [Fintype β] [DecidableEq β]
    (Y : Var F → End K (β → K)) {d : ℕ} (h : (compile F).Approx Y d) :
    NCPoly.rank F (recover F Y) ≤ ∑ i, rk (Y ((compile F).output i)) + overhead F * d := by
  let A (i r : σ) := Y (.left i r)
  let B (r : σ) (j : τ) := Y (.right r j)
  let E (r : σ) := Y (.out r)
  let L := (blockOp A).comp ((diagonalOp E).comp (blockOp B))
  let P := blockOp (fun i j => eval (fun a => Y (.input a)) (F i j))
  have hl : rk L ≤ ∑ i, rk (Y ((compile F).output i)) := factor_rank_le A E _
  have hr : rk (P-L) ≤ overhead F * d := by
    apply (block_rank_le _).trans
    simp only [overhead,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    rw [block_sub]
    unfold P L
    rw [block_blockOp,block_factor]
    simp only [block_blockOp]
    exact factor_near F Y h i j
  rw [block_eval_rank,recover,actions_matrices]
  exact (rk_le P L).trans (Nat.add_le_add hl hr)

end
end NCPoly
