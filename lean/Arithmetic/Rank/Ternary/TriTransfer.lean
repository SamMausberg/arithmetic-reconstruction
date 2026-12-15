import Arithmetic.Rank.Ternary.TriCompile
import Arithmetic.Rank.Ternary.Tri94
import Arithmetic.Rank.Profiles.NCBlocks

/-!
# The single-unit switch for arbitrary polynomial equations

The construction is independent of the field and block size. At positive
size N the fitting rank is 3N plus the indicator of failure of the
specified system of matrix equations. The alphabet may even be infinite,
since the graph only uses the finitely many symbols occurring in the
matrix.
-/

namespace RankGap.Ternary.Compile

open Module Transfer NCPoly Graph922
open scoped Classical

variable {Γ σ τ K : Type*} [Fintype σ] [Fintype τ] [Field K]
    (F : Matrix σ τ (Expr Γ)) {N : ℕ}

def HasSolution (K : Type*) [Field K] (N : ℕ) : Prop :=
  ∃ X : Γ → Matrix (Fin N) (Fin N) K, ∀ i j, eval X (F i j) = 0

theorem action_zero_iff (X : Γ → Matrix (Fin N) (Fin N) K) (p : Expr Γ) :
    eval (actions X) p = 0 ↔ eval X p = 0 := by
  rw [←eval_actions]
  exact (map_eq_zero_iff Matrix.toLinAlgEquiv' Matrix.toLinAlgEquiv'.injective)

theorem rank_zero_iff (X : Γ → Matrix (Fin N) (Fin N) K) :
    NCPoly.rank F X = 0 ↔ ∀ i j, eval X (F i j) = 0 := by
  rw [block_eval_rank]
  let A := fun i j => eval (actions X) (F i j)
  constructor
  · intro h i j
    have hh : blockOp A = 0 := rank0 h
    apply (action_zero_iff X _).mp
    change A i j = 0
    rw [←block_blockOp A i j,hh]
    simp [block]
  · intro h
    have a : ∀ i j, A i j = 0 := fun i j => (action_zero_iff X _).mpr (h i j)
    have z : blockOp A = 0 := by
      apply LinearMap.ext
      intro x
      funext i
      simp [blockOp_apply,a]
    exact (congrArg rk z).trans rk_zero

theorem solvable_iff (K : Type*) [Field K] (N : ℕ) :
    Solvable (program F) K N ↔ HasSolution F K N := by
  rw [representations]
  constructor
  · rintro ⟨Y,h⟩
    refine ⟨matrices Y,fun i j => (action_zero_iff _ _).mp ?_⟩
    rw [actions_matrices,h]
  · rintro ⟨X,h⟩
    exact ⟨actions X,fun i j => (action_zero_iff X _).mpr (h i j)⟩

theorem membership (K : Type*) [Field K] (N : ℕ) :
    3*N ∈ rankSet K (G F) N ↔ HasSolution F K N :=
  (exact_iff (program F)).trans (solvable_iff F K N)

theorem value (K : Type*) [Field K] : fractionalHaemers K (G F) = 3 := by
  apply rate_three _ _ (fun _ _ _ h => below (program F) h)
  intro n hn
  obtain ⟨Y,a⟩ := one_error F K hn
  exact above (program F) Y a

theorem profile (K : Type*) [Field K] (hN : 0 < N) :
    IsLeast (rankSet K (G F) N) (3*N + if HasSolution F K N then 0 else 1) := by
  split
  next h => exact exact_profile (program F) ((solvable_iff F K N).mpr h)
  next h => exact failed_profile (program F) (mt (solvable_iff F K N).mp h) (one_error F K hN)

theorem transfer (K : Type*) [Field K] (hN : 0 < N) {c : ℕ}
    (hc : IsLeast {r | ∃ X : Γ → Matrix (Fin N) (Fin N) K, r = NCPoly.rank F X} c) :
    IsLeast (rankSet K (G F) N) (3*N + if c = 0 then 0 else 1) ∧
      (3*N ∈ rankSet K (G F) N ↔ c = 0) := by
  have h : HasSolution F K N ↔ c = 0 := by
    constructor
    · rintro ⟨X,hx⟩
      exact Nat.eq_zero_of_le_zero (hc.2 ⟨X,((rank_zero_iff F X).mpr hx).symm⟩)
    · intro hz
      obtain ⟨X,hx⟩ := hc.1
      exact ⟨X,(rank_zero_iff F X).mp (hx.symm.trans hz)⟩
  refine ⟨?_,(membership F K N).trans h⟩
  simpa only [h] using profile F K hN

end RankGap.Ternary.Compile
