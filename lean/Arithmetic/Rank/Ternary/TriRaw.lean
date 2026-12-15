import Arithmetic.Rank.Ternary.TriReadRank
import Arithmetic.Rank.Ternary.TriSupport
import Arithmetic.Rank.Profiles.NCBlocks

/-!
# A polynomial matrix checked directly by the three-coordinate graph

This variant has no switch. Each expression is checked at its final
wire. A single small error at a gate can affect multiple entries, so
the lower estimate charges all occurrences of that gate.
-/

namespace RankGap.Ternary.Raw

open Module Transfer NCPoly Arithmetic Graph922

variable {Γ σ τ K V : Type*} (F : Matrix σ τ (Expr Γ))
    [Field K] [AddCommGroup V] [Module K V] {N d : ℕ}

abbrev Index := (Σ i : σ × τ, Fin (rules (F i.1 i.2)).length) ⊕ (σ × τ)

def test (a : Expr Γ) : Gate (Token Γ) := ⟨.add,Arithmetic.wire a,.zero,.zero⟩

def circuit : Circuit (Token Γ) (Index F)
  | .inl ⟨i,j⟩ => (rules (F i.1 i.2)).get j
  | .inr i => test (F i.1 i.2)

theorem test_residual (Y : Token Γ → End K V) (i : σ) (j : τ) :
    (circuit F (.inr (i,j))).residual Y = Y (.inl (F i j)) := by
  change Y (.inl (F i j)) + 0 - 0 = _
  rw [add_zero,sub_zero]

theorem entry [FiniteDimensional K V] (Y : Token Γ → End K V)
    (h : Approx (circuit F) Y d) (i : σ) (j : τ) :
    rk (eval (input Y) (F i j)) ≤ (1+(rules (F i j)).length)*d := by
  have t : rk (Y (.inl (F i j))) ≤ d := by
    rw [←test_residual F Y i j]
    exact h _
  have p := rule_bound Y d (F i j) (by
    intro g hg
    obtain ⟨n,rfl⟩ := List.mem_iff_get.mp hg
    exact h (.inl ⟨(i,j),n⟩))
  rw [Nat.add_mul,one_mul]
  exact p.symm.rank.trans (Nat.add_le_add_right t _)

theorem assignment (X : Γ → End K V) (hx : ∀ i j, rk (eval X (F i j)) ≤ d) :
    Approx (circuit F) (assign X 0 0) d := by
  rintro (⟨i,j⟩|⟨i,j⟩)
  · have a : (circuit F (.inl ⟨i,j⟩)).residual (assign X 0 0) = 0 :=
      rules_ok X 0 0 _ _ (List.get_mem _ j)
    rw [a,rk_zero]
    exact Nat.zero_le _
  · rw [test_residual]
    exact hx i j

variable [Fintype σ] [Fintype τ]

def size : ℕ := ∑ i, ∑ j, (1+(rules (F i j)).length)

def factor : ℕ := Stable.cost * (1 + size F)

theorem factor_pos : 0 < factor F := Nat.mul_pos (by decide) (by omega)

omit [Fintype τ] in
theorem block_entry (L : (τ → Fin N → K) →ₗ[K] (σ → Fin N → K)) (i : σ) (j : τ) :
    rk (block L i j) ≤ rk L :=
  (rk_comp_right _ _).trans (rk_comp_left _ _)

theorem from_cost (X : Γ → Matrix (Fin N) (Fin N) K) :
    Approx (circuit F) (assign (actions X) 0 0) (NCPoly.rank F X) := by
  apply assignment
  intro i j
  rw [block_eval_rank]
  have e := block_entry (blockOp fun i j => eval (actions X) (F i j)) i j
  rwa [block_blockOp] at e

theorem to_cost (Y : Token Γ → End K (Fin N → K)) (h : Approx (circuit F) Y d) :
    NCPoly.rank F (matrices (input Y)) ≤ size F * d := by
  rw [block_eval_rank,actions_matrices]
  apply (block_rank_le _).trans
  rw [size,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [block_blockOp]
  exact entry F Y h i j

noncomputable section

abbrev Wire := Support.Wire (circuit F)
abbrev Label := Node (Wire F) (Index F)

def program : Circuit (Wire F) (Index F) := Support.small (circuit F)

def G : SimpleGraph (Label F) := graph (program F)

theorem top (X : Γ → Matrix (Fin N) (Fin N) K) :
    ∃ r ∈ rankSet K (G F) N, r ≤ 3*N + NCPoly.rank F X :=
  above (program F) _ (Support.app_restrict (circuit F) _ (from_cost F X))

theorem bottom (hr : 3*N+d ∈ rankSet K (G F) N) :
    ∃ X : Γ → Matrix (Fin N) (Fin N) K, NCPoly.rank F X ≤ factor F * d := by
  obtain ⟨Y,hY⟩ := Stable.recover (program F) hr
  have h : Approx (circuit F) (Support.extend (circuit F) Y) (Stable.cost*d) := by
    intro i
    rw [←Support.residual,Support.section_eq]
    exact hY i
  refine ⟨_,(to_cost F _ h).trans ?_⟩
  rw [factor,←Nat.mul_assoc,Nat.mul_comm (size F)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

end
end RankGap.Ternary.Raw
