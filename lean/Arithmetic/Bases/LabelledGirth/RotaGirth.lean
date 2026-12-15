import Arithmetic.Bases.LabelledGirth.RotaGirthSolve
import Arithmetic.Bases.LabelledGirth.RotaGirthCount
import Arithmetic.Bases.LabelledGirth.RotaGirthLocal
import Arithmetic.Bases.LabelledGirth.RotaGirthSeeds
import Arithmetic.Bases.LabelledGirth.RotaGirthPlanted
import Arithmetic.Bases.LabelledGirth.RotaGirthEstimates
import Arithmetic.Bases.Arrays.RotaRegularMatch

/-!
# Rota's basis conjecture for high girth
All occurrences are distinguished. The girth hypothesis is on these labels.
-/
noncomputable section
namespace Rota.Girth
open Set Matroid Real

theorem finite {α ι : Type*} [Fintype α] [Fintype ι] {n d a b p s₀ : ℕ} {t : ℝ}
    {M : Matroid α} {c : α → ι} (params : Params n d a b p s₀ t)
    (hι : Fintype.card ι = n) (hM : M.E = Set.univ) (hr : rk M Set.univ = n)
    (hg : HighGirth M n d) (hc : ∀ i, M.IsBase {x | c x = i}) : Solved M c := by
  have hb (i : ι) : (Regular.part Set.univ c i).ncard = n := by
    simpa only [Regular.part,Set.mem_univ,true_and] using base_sizes hM hr (hc i)
  have hα : Fintype.card α = n^2 := by
    simpa only [Set.ncard_univ,Nat.card_eq_fintype_card,hι,sq] using Regular.total hb
  obtain ⟨S⟩ := seedAssertion α ι n d a b p s₀ t M c params hι hα hM hr hg hc
  obtain ⟨D⟩ := plant hι hM hr hc S
  exact solve_of_plant (localAssertion α ι) (countAssertion α) params hι hα hM hr hg hc D

/-- The explicit threshold is independent of the types used for rows and labels. -/
theorem explicit_bound {α ι : Type*} [Fintype α] [Fintype ι] {n d a : ℕ} {ε : ℝ}
    {M : Matroid α} {c : α → ι} (he : 0 < ε)
    (ha : 1000 ≤ a) (hea : 64 ≤ ((a:ℝ)-1)*ε)
    (hn : lowerBound a ε ≤ n) (hd : (2+ε)*(d:ℝ)^2 ≤ n*log n)
    (hι : Fintype.card ι = n) (hM : M.E = Set.univ) (hr : rk M Set.univ = n)
    (hg : HighGirth M n d) (hc : ∀ i, M.IsBase {x | c x = i}) : Solved M c := by
  obtain ⟨_,_,_,_,P⟩ := estimates he ha hea hn hd
  exact finite P hι hM hr (fun X hx => hg X (by omega)) hc

/-- Over arbitrary finite matroids, uniformly in the deficit d. -/
theorem high_girth {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d : ℕ, (2+ε)*(d:ℝ)^2 ≤ n*log n →
    ∀ {α ι : Type*} [Fintype α] [Fintype ι] (M : Matroid α) (c : α → ι),
      Fintype.card ι = n → M.E = Set.univ → rk M Set.univ = n →
      (∀ X : Set α, X.ncard ≤ n - d → M.Indep X) →
      (∀ i, M.IsBase {x | c x = i}) →
      ∃ A : ι → ι → α, Function.Bijective (Function.uncurry A) ∧
        (∀ i j, c (A i j) = i) ∧ (∀ j, M.IsBase (Set.range fun i => A i j)) := by
  obtain ⟨N,hN⟩ := parameters he
  refine ⟨N,?_⟩
  intro n hn d hd α ι _ _ M c hι hM hr hg hc
  obtain ⟨d',_,_,_,_,_,hdd',P⟩ := hN n hn d hd
  obtain ⟨A,⟨h₁,h₂⟩,h₃⟩ := finite (c:=c) P hι hM hr (fun X hx => hg X (by omega)) hc
  exact ⟨A,h₁,h₂,h₃⟩

end Rota.Girth
