import Arithmetic.Rank.Machines.RankTapePolynomial

/-!
One fixed polynomial matrix per writer. A bounded prefix gives an exact
normalized rank, by restriction of scalars from the field of the tag.
-/
namespace RankUniversal.Tape.Polynomial
open Module NCPoly
open Calendar.Polynomial (Letter Failure rel target encode target_eq encode_good encode_target)
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2000000

abbrev Oct (α : Type*) := Calendar.Polynomial.Eight α
abbrev Times (α : Type*) := Oct (Oct α)
abbrev Rows (ι : Type*) := Option Bool ⊕ Times (Failure ι ⊕ Tests)
abbrev Cols := Unit ⊕ Times (Unit ⊕ Unit)

variable {ι K β : Type*} [Field K] (p : Writer ι)

def oct {σ τ : Type*} (F : Matrix σ τ (Expr ι)) : Matrix (Oct σ) (Oct τ) (Expr ι) :=
  let a := diagSum F F
  let b := diagSum a a
  diagSum b b

def objective : Matrix (Rows ι) Cols (Expr (Name ι)) :=
  let a := relabel Sum.inl (stack (rel p.schedule))
  let b := stack (extra p)
  diagSum (relabel Sum.inl (stack target)) (oct (oct (diagSum a b)))

section Rank
variable [Fintype β] [DecidableEq β]

theorem rank_oct {σ τ : Type*} [Fintype τ] (F : Matrix σ τ (Expr ι))
    (X : ι → Matrix β β K) : NCPoly.rank (oct F) X = 8*NCPoly.rank F X := by
  simp only [oct,rank_diagSum]
  omega

set_option maxHeartbeats 1800000 in
theorem rank_formula (X : Name ι → Matrix β β K) :
    NCPoly.rank (objective p) X =
      finrank K (β → K) - finrank K (common target (front (actions X))) +
        64*((finrank K (β → K) - finrank K (common (rel p.schedule) (front (actions X)))) +
        (finrank K (β → K) - finrank K (common (extra p) (actions X)))) := by
  simp only [objective,rank_diagSum,rank_oct,rank_relabel,rank_stack,← Nat.mul_assoc]
  rfl

theorem decoded_rank (X : Name ι → Matrix β β K) :
    NCPoly.rank (objective p) X = (decoded p (actions X)).cost := by
  rw [rank_formula,target_eq p.schedule]
  rfl

theorem encoded_rank {s : Calendar.System p.schedule K (β → K)} (c : Core s)
    (hg : s.G = ⊤) (he : c.E = ⊤) (hr : c.Reads) :
    NCPoly.rank (objective p) (matrices (encoded c)) = c.cost := by
  have hb : s.G = common (rel p.schedule) (encode s) :=
    le_antisymm (encode_good s) (by rw [hg]; exact le_top)
  have hc : c.E = common (extra p) (encoded c) :=
    le_antisymm (encoded_good c hr) (by rw [he]; exact le_top)
  rw [rank_formula,actions_matrices,encoded_front,encode_target,← hb,← hc]
  rfl

end Rank

theorem upper_tag (m : ℕ) [CharP K m] {k : ℕ} (t : Tag K k) :
    1-p.reward m k ∈ NCPoly.costs K (objective p) := by
  obtain ⟨s,c,hg,he,hr,hs⟩ := exact_reward t p m
  have hn : 0 < RankClock.total k := by unfold RankClock.total; positivity
  refine ⟨_,hn,matrices (encoded c),?_⟩
  rw [encoded_rank p c hg he hr,← hs,Core.score,finrank_pi,Fintype.card_fin]

theorem upper (K : Type*) [Field K] (m : ℕ) [CharP K m] (k : ℕ) :
    1-p.reward m k ∈ NCPoly.costs K (objective p) := by
  apply prefix_descent (k := k)
  intro E t
  letI := charP_of_injective_algebraMap' K E m
  exact upper_tag p m t

theorem lower (m : ℕ) [CharP K m] (γ : ℝ) (hγ : ∀ k, p.reward m k ≤ γ) :
    1-γ ∈ lowerBounds (NCPoly.costs K (objective p)) := by
  rintro v ⟨n,hn,X,rfl⟩
  have hs := (decoded p (actions X)).lower m (reads p _) (by simpa [finrank_pi] using hn) γ hγ
  rw [decoded_rank]
  simpa only [Core.score,finrank_pi,Fintype.card_fin] using hs

theorem least (K : Type*) [Field K] (m : ℕ) [CharP K m] (k : ℕ)
    (h : ∀ j ≥ k, p.digitAt m j = 0) :
    IsLeast (NCPoly.costs K (objective p)) (1-p.reward m k) := by
  refine ⟨upper p K m k,lower p m _ ?_⟩
  intro j
  rcases Nat.le_total j k with hj|hj
  · clear h
    induction k, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ l _ ih =>
      rw [p.reward_step]
      exact ih.trans (le_add_of_nonneg_right (by positivity))
  · induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => simpa [p.reward_step,h j hj] using ih

end
end RankUniversal.Tape.Polynomial
