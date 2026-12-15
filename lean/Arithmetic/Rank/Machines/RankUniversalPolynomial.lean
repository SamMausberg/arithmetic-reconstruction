import Arithmetic.Rank.Machines.RankUniversalEncode
import Arithmetic.Rank.Machines.RankUniversalExact
import Arithmetic.Rank.Machines.RankUniversalExtension

/-!
A finite matrix of noncommutative polynomials for every register program.
The normalized rank is at least one minus every upper bound on the
prefix rewards. For each finite prefix its complementary reward occurs
as an exact normalized rank over any field.
-/
namespace RankUniversal.Polynomial
open NCPoly Module
noncomputable section

abbrev Quad (α : Type*) := (α ⊕ α) ⊕ (α ⊕ α)
abbrev Eight (α : Type*) := Quad α ⊕ Quad α
abbrev Copies (α : Type*) := Eight α ⊕ (Eight α ⊕ Eight α)
abbrev Rows (ι : Type*) := Option Bool ⊕ Copies (Failure ι)
abbrev Cols := Unit ⊕ Copies Unit

variable {ι K β : Type*} [Field K] (p : Machine ι)

def objective : Matrix (Rows ι) Cols (Expr (Letter ι)) :=
  let a := stack (rel p)
  let b := diagSum a a
  let c := diagSum b b
  let d := diagSum c c
  diagSum (stack target) (diagSum d (diagSum d d))

section Substitution
variable [Fintype β] [DecidableEq β]

set_option maxHeartbeats 3000000 in
theorem rank_formula (X : Letter ι → Matrix β β K) :
    NCPoly.rank (objective p) X =
      finrank K (β → K) - finrank K (common target (actions X)) +
        24*(finrank K (β → K) - finrank K (common (rel p) (actions X))) := by
  simp only [objective,rank_diagSum,rank_stack]
  omega

theorem decoded_rank (X : Letter ι → Matrix β β K) :
    NCPoly.rank (objective p) X = (decode p (actions X)).rawCost := by
  rw [rank_formula,target_eq p]
  rfl

theorem encoded_rank (s : System p K (β → K)) (h : s.G = ⊤) :
    NCPoly.rank (objective p) (matrices (encode s)) = s.rawCost := by
  have he : s.G = common (rel p) (encode s) :=
    le_antisymm (encode_good s) (by rw [h]; exact le_top)
  rw [rank_formula,actions_matrices,encode_target,System.rawCost,System.v,System.loss,← he]

end Substitution

theorem upper_tag {k : ℕ} (t : Tag K k) :
    1-p.reward k ∈ NCPoly.costs K (objective p) := by
  obtain ⟨s,hg,hs⟩ := exact_reward p t
  have hn : 0 < RankClock.total k := by unfold RankClock.total; positivity
  refine ⟨_,hn,matrices (encode s),?_⟩
  rw [encoded_rank p s hg,← hs,System.score,finrank_pi,Fintype.card_fin]

theorem upper (K : Type*) [Field K] (k : ℕ) :
    1-p.reward k ∈ NCPoly.costs K (objective p) := by
  apply prefix_descent (k := k)
  intro E t
  exact upper_tag p t

theorem lower (γ : ℝ) (hγ : ∀ k, p.reward k ≤ γ) :
    1-γ ∈ lowerBounds (NCPoly.costs K (objective p)) := by
  rintro v ⟨n,hn,X,rfl⟩
  have hs := (decode p (actions X)).lower_bound (by simpa [finrank_pi] using hn) γ hγ
  rw [decoded_rank]
  simpa only [System.score,finrank_pi,Fintype.card_fin] using hs

theorem profile (K : Type*) [Field K] (γ : ℝ) :
    IsGLB (NCPoly.costs K (objective p)) (1-γ) ↔ IsLUB (Set.range p.reward) γ := by
  constructor
  · intro h
    constructor
    · rintro w ⟨k,rfl⟩
      linarith only [h.1 (upper p K k)]
    · intro v hv
      have hl := lower (K := K) p v (fun k => hv (Set.mem_range_self k))
      linarith only [h.2 hl]
  · intro h
    refine ⟨lower p γ (fun k => h.1 (Set.mem_range_self k)),?_⟩
    intro v hv
    have hu : 1-v ∈ upperBounds (Set.range p.reward) := by
      rintro _ ⟨k,rfl⟩
      linarith only [hv (upper p K k)]
    linarith only [h.2 hu]

theorem attained_if_stops (K : Type*) [Field K] (k : ℕ) (h : ∀ j ≥ k, p.emit j = 0) :
    IsLeast (NCPoly.costs K (objective p)) (1-p.reward k) := by
  refine ⟨upper p K k,lower p _ ?_⟩
  intro j
  rcases Nat.le_total j k with hj|hj
  · exact p.reward_mono hj
  · induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => simpa [p.reward_step,h j hj] using ih

end
end RankUniversal.Polynomial
