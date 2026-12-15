import Arithmetic.Rank.Fields.RankPrimeEncode
import Arithmetic.Rank.Fields.RankPrimeExact
import Arithmetic.Rank.Machines.RankUniversalExtension

/-!
A finite matrix of noncommutative polynomials for every register program.
The normalized rank is at least one minus every upper bound on the
prefix rewards. For each finite prefix its complementary reward occurs
as an exact normalized rank over any field.
-/
namespace RankUniversal.Calendar.Polynomial
open NCPoly Module
noncomputable section

abbrev Quad (α : Type*) := (α ⊕ α) ⊕ (α ⊕ α)
abbrev Eight (α : Type*) := Quad α ⊕ Quad α
abbrev Copies (α : Type*) := Eight α ⊕ (Eight α ⊕ Eight α)
abbrev Rows (ι : Type*) := Option Bool ⊕ Copies (Failure ι)
abbrev Cols := Unit ⊕ Copies Unit

variable {ι K β : Type*} [Field K] (p : Schedule ι)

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

variable {κ : Type*} {m : ℕ} [CharP K m] {q : Machine κ} {f : ι → κ}
    (r : p.Tracks m q f)

include r

theorem upper_tag {k : ℕ} (t : Tag K k) :
    1-q.reward k ∈ NCPoly.costs K (objective p) := by
  obtain ⟨s,hg,hs⟩ := exact_reward t r
  have hn : 0 < RankClock.total k := by unfold RankClock.total; positivity
  refine ⟨_,hn,matrices (encode s),?_⟩
  rw [encoded_rank p s hg,← hs,System.score,finrank_pi,Fintype.card_fin]

theorem upper (K : Type*) [Field K] [CharP K m] (k : ℕ) :
    1-q.reward k ∈ NCPoly.costs K (objective p) := by
  apply prefix_descent (k := k)
  intro E t
  letI := charP_of_injective_algebraMap' K E m
  exact upper_tag p r t

theorem lower (γ : ℝ) (hγ : ∀ k, q.reward k ≤ γ) :
    1-γ ∈ lowerBounds (NCPoly.costs K (objective p)) := by
  rintro v ⟨n,hn,X,rfl⟩
  have hs := (decode p (actions X)).lower_bound r (by simpa [finrank_pi] using hn) γ hγ
  rw [decoded_rank]
  simpa only [System.score,finrank_pi,Fintype.card_fin] using hs

theorem profile (K : Type*) [Field K] [CharP K m] (γ : ℝ) :
    IsGLB (NCPoly.costs K (objective p)) (1-γ) ↔ IsLUB (Set.range q.reward) γ := by
  constructor
  · intro h
    constructor
    · rintro w ⟨k,rfl⟩
      linarith only [h.1 (upper p r K k)]
    · intro v hv
      have hl := lower (K := K) p r v (fun k => hv (Set.mem_range_self k))
      linarith only [h.2 hl]
  · intro h
    refine ⟨lower p r γ (fun k => h.1 (Set.mem_range_self k)),?_⟩
    intro v hv
    have hu : 1-v ∈ upperBounds (Set.range q.reward) := by
      rintro _ ⟨k,rfl⟩
      linarith only [hv (upper p r K k)]
    linarith only [h.2 hu]

theorem attained_if_stops (K : Type*) [Field K] [CharP K m] (k : ℕ) (h : ∀ j ≥ k, q.emit j = 0) :
    IsLeast (NCPoly.costs K (objective p)) (1-q.reward k) := by
  refine ⟨upper p r K k,lower p r _ ?_⟩
  intro j
  rcases Nat.le_total j k with hj|hj
  · exact q.reward_mono hj
  · induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => simpa [q.reward_step,h j hj] using ih

end
end RankUniversal.Calendar.Polynomial
