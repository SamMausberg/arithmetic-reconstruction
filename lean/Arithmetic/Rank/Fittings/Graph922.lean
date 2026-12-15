import Arithmetic.Rank.Fittings.CorrectModel
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.NormNum

/-!
# One graph with block minimum rank 8N+1 over every field

The graph is simple and undirected. The matrices may be nonsymmetric.
We use the mathematical infimum over all positive block sizes and all
fitting matrices, with real values for normalized ranks. The theorem on
nonattainment is uniform in the ground field.
-/

namespace RankGap.Graph922

open Module

variable (K : Type*) [Field K] {N : ℕ}

/-- Matching matrices exist at every positive block size. -/
theorem matrix_upper (hN : 0 < N) :
    ∃ M : BlockMatrix K N, Represents M ∧ M.rank ≤ 8 * N + 1 :=
  (Cycle.model K hN).upper (by rw [finrank_pi, Fintype.card_fin])

theorem matrix_exact (hN : 0 < N) :
    ∃ M : BlockMatrix K N, Represents M ∧ M.rank = 8 * N + 1 := by
  obtain ⟨M,fit,upper⟩ := matrix_upper K hN
  exact ⟨M,fit,le_antisymm upper (matrix_lower M hN fit)⟩

theorem nonedge_irrefl (i : Node) : ¬Nonedge i i := by
  intro h
  obtain ⟨M,fit,_⟩ := matrix_upper ℚ (N := 1) (by decide)
  have zero := fit.2 i i h 0 0
  simp [fit.1] at zero

def graph : SimpleGraph Node where
  Adj i j := i ≠ j ∧ ¬ Nonedge i j
  symm := by
    intro i j h
    exact ⟨Ne.symm h.1,fun q => h.2 (Or.symm q)⟩
  loopless := fun _ h => h.1 rfl

/-- Standard block representation of an arbitrary undirected graph.
No conditions are imposed on entries of blocks on edges. -/
def FitsGraph {α : Type*} {F : Type*} [Field F] (G : SimpleGraph α)
    (M : Matrix (α × Fin N) (α × Fin N) F) : Prop :=
  (∀ i a b, M (i,a) (i,b) = if a = b then 1 else 0) ∧
  (∀ i j, i ≠ j → ¬G.Adj i j → ∀ a b, M (i,a) (j,b) = 0)

theorem fits_graph_iff (M : BlockMatrix K N) : FitsGraph graph M ↔ Represents M := by
  constructor
  · rintro ⟨d,h⟩
    refine ⟨d,?_⟩
    intro i j h'
    exact h i j (by intro e; subst j; exact nonedge_irrefl i h') (fun a => a.2 h')
  · rintro ⟨d,h⟩
    exact ⟨d, fun i j neq n => h i j (by by_contra no; exact n ⟨neq,no⟩)⟩

def rankSet {α : Type*} [Fintype α] (G : SimpleGraph α) (N : ℕ) : Set ℕ :=
  {r | ∃ M : Matrix (α × Fin N) (α × Fin N) K, FitsGraph G M ∧ M.rank = r}

/-- Exact minimum rank, uniformly in the field and the positive integer N. -/
theorem profile (hN : 0 < N) : IsLeast (rankSet K graph N) (8 * N + 1) := by
  constructor
  · obtain ⟨M,fit,eq⟩ := matrix_exact K hN
    exact ⟨M, (fits_graph_iff K M).mpr fit, eq⟩
  · rintro _ ⟨M,fit,rfl⟩
    exact matrix_lower M hN ((fits_graph_iff K M).mp fit)

/-- At scalar block size the ordinary Haemers minimum rank equals 9. -/
theorem scalar : IsLeast (rankSet K graph 1) 9 := profile K (by decide)

def ratios {α : Type*} [Fintype α] (G : SimpleGraph α) : Set ℝ :=
  {x | ∃ N : ℕ, 0 < N ∧ ∃ r ∈ rankSet K G N, x = (r : ℝ) / N}

noncomputable def fractionalHaemers {α : Type*} [Fintype α] (G : SimpleGraph α) : ℝ :=
  sInf (ratios K G)

theorem gap {x : ℝ} (hx : x ∈ ratios K graph) : 8 < x := by
  obtain ⟨n,hn,r,hr,rfl⟩ := hx
  have h : 8 * n < r := (profile K hn).2 hr
  exact (lt_div_iff₀ (Nat.cast_pos.mpr hn : 0 < (n : ℝ))).mpr (by exact_mod_cast h)

theorem sequence (hN : 0 < N) : (8 : ℝ) + 1 / N ∈ ratios K graph := by
  refine ⟨N,hN,_,(profile K hN).1,?_⟩
  have nz : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_div, mul_div_cancel_right₀ _ nz]
  norm_num

theorem greatest_lower_bound : IsGLB (ratios K graph) 8 := by
  refine ⟨fun _ hx => (gap K hx).le,?_⟩
  intro x h
  by_contra bad
  have pos : 0 < x - 8 := sub_pos.mpr (lt_of_not_ge bad)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt pos
  have le := h (sequence K (Nat.succ_pos n))
  rw [Nat.cast_succ] at le
  exact (not_lt_of_ge le) ((add_comm _ _).trans_lt (lt_sub_iff_add_lt.mp hn))

theorem value : fractionalHaemers K graph = 8 :=
  (greatest_lower_bound K).csInf_eq ⟨_,sequence K (Nat.succ_pos 0)⟩

theorem unattained : fractionalHaemers K graph ∉ ratios K graph := by
  rw [value]
  intro h
  exact (lt_irrefl _) (gap K h)

/-- The graph in the existential quantifier is chosen before the field. -/
theorem universal_counterexample :
    ∃ G : SimpleGraph Node, ∀ (F : Type*) [Field F],
      (∀ n : ℕ, 0 < n → IsLeast (rankSet F G n) (8 * n + 1)) ∧
      fractionalHaemers F G = 8 ∧ fractionalHaemers F G ∉ ratios F G :=
  ⟨graph,fun F _ => ⟨fun _ h => profile F h, value F, unattained F⟩⟩

end RankGap.Graph922
