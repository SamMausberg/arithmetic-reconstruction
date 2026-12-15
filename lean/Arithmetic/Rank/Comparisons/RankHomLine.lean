import Arithmetic.Rank.Comparisons.RankHomThree

/-! Two neighboring inclusions force a chain to have only its main diagonal. -/
namespace RankHom.Three
variable {K : Type*} [Field K] {m : ℕ}

theorem line (x : Ports m → Ports m → K)
    (top : ∀ i : Fin m, x i.succ 0 = 0)
    (bot : ∀ i : Fin m, x i.castSucc (Fin.last m) = 0)
    (step : ∀ i j : Fin m, x i.succ j.succ = x i.castSucc j.castSucc)
    (i j : Ports m) : x i j = if i = j then x 0 0 else 0 := by
  have h₁ (p q : Ports m) (hp : q ≤ p) : x p q = if p = q then x 0 0 else 0 := by
    induction p using Fin.induction generalizing q with
    | zero =>
      have h : q = 0 := le_antisymm hp (Fin.zero_le _)
      simp [h]
    | succ p ih =>
      induction q using Fin.cases with
      | zero => simp [top]
      | succ q =>
        rw [step,ih q.castSucc (Fin.succ_le_succ_iff.mp hp)]
        simp
  have h₂ (p q : Ports m) (hp : p < q) : x p q = 0 := by
    induction q using Fin.reverseInduction generalizing p with
    | last =>
      induction p using Fin.lastCases with
      | last => exact (lt_irrefl _ hp).elim
      | cast p => exact bot p
    | cast q ih =>
      induction p using Fin.lastCases with
      | last => exact ((Fin.le_last _).not_gt hp).elim
      | cast p => rw [← step,ih p.succ (Fin.succ_lt_succ_iff.mpr hp)]
  rcases le_or_gt j i with h|h
  · exact h₁ i j h
  · rw [h₂ i j h,if_neg h.ne]

end RankHom.Three
