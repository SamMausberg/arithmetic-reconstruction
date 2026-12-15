import Arithmetic.Bases.Packing.RotaReachApplication
import Arithmetic.Bases.LabelledGirth.RotaGirthReachLocal

/-!
# Deterministic search at deficit n^(1-ε)
-/
noncomputable section
open Real
namespace Rota.Girth

theorem explicit_search {α ι : Type*} [Fintype α] [Fintype ι] {n d : ℕ}
    {M : Matroid α} {c : α → ι}
    (h : 100000*(d:ℝ) * exp (√(log 2 * log (10*d))) ≤ n)
    (hι : Fintype.card ι = n) (hM : M.E = Set.univ) (hr : rk M Set.univ = n)
    (hg : HighGirth M n d) (hc : ∀ i, M.IsBase {x | c x = i}) : Solved M c :=
  reach_explicit (reachLocal α ι) h hι hM hr hg hc

theorem almost_linear {α ι : Type*} [Fintype α] [Fintype ι] {n d : ℕ}
    {M : Matroid α} {c : α → ι}
    (h : (d:ℝ) ≤ n * exp (-√(log 2 * log n)) / 100000)
    (hι : Fintype.card ι = n) (hM : M.E = Set.univ) (hr : rk M Set.univ = n)
    (hg : HighGirth M n d) (hc : ∀ i, M.IsBase {x | c x = i}) : Solved M c :=
  reach_almost_linear (reachLocal α ι) h hι hM hr hg hc

theorem every_exponent {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d : ℕ, (d:ℝ) ≤ (n:ℝ)^(1-ε) →
    ∀ {α ι : Type*} [Fintype α] [Fintype ι] (M : Matroid α) (c : α → ι),
      Fintype.card ι = n → M.E = Set.univ → rk M Set.univ = n →
      (∀ X : Set α, X.ncard ≤ n - d → M.Indep X) →
      (∀ i, M.IsBase {x | c x = i}) →
      ∃ A : ι → ι → α, Function.Bijective (Function.uncurry A) ∧
        (∀ i j, c (A i j) = i) ∧ (∀ j, M.IsBase (Set.range fun i => A i j)) := by
  refine ⟨searchThreshold ε, ?_⟩
  intro n hn d hd α ι _ _ M c hι hM hr hg hc
  obtain ⟨A,⟨h₁,h₂⟩,h₃⟩ := reach_exponent (reachLocal α ι) he hn hd hι hM hr hg hc
  exact ⟨A,h₁,h₂,h₃⟩

end Rota.Girth
