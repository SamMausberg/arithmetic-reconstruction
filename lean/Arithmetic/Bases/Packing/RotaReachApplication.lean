import Arithmetic.Bases.LabelledGirth.RotaGirthReach
import Arithmetic.Bases.Arrays.RotaZero
import Arithmetic.Bases.Arrays.RotaRegularMatch
import Arithmetic.Bases.Packing.RotaReachRate

/-!
# Uniform statements from the search
-/
noncomputable section
open Real
namespace Rota.Girth

variable {α ι : Type*} [Fintype α] [Fintype ι] {n d : ℕ}
  {M : Matroid α} {c : α → ι}

theorem reach_explicit (hl : ReachLocal α ι)
    (h : 100000*(d:ℝ) * exp (√(log 2 * log (10*d))) ≤ n)
    (hι : Fintype.card ι = n) (hM : M.E = Set.univ) (hr : rk M Set.univ = n)
    (hg : HighGirth M n d) (hc : ∀ i, M.IsBase {x | c x = i}) : Solved M c := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · exact zero_deficit hι hM hr hg hc
  obtain ⟨T,hT,hbig,h₁,h₂,h₃⟩ := reach_numbers hd h
  have hb (i : ι) : (Regular.part Set.univ c i).ncard = n := by
    simpa only [Regular.part,Set.mem_univ,true_and] using base_sizes hM hr (hc i)
  have hα : Fintype.card α = n^2 := by
    simpa only [Set.ncard_univ,Nat.card_eq_fintype_card,hι,sq] using Regular.total hb
  exact reach hl hd hT hbig h₁ h₂ h₃ hι hα hM hr hg hc

theorem reach_almost_linear (hl : ReachLocal α ι)
    (h : (d:ℝ) ≤ n * exp (-√(log 2 * log n)) / 100000)
    (hι : Fintype.card ι = n) (hM : M.E = Set.univ) (hr : rk M Set.univ = n)
    (hg : HighGirth M n d) (hc : ∀ i, M.IsBase {x | c x = i}) : Solved M c := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · exact zero_deficit hι hM hr hg hc
  exact reach_explicit hl (reach_of_order hd h) hι hM hr hg hc

theorem reach_exponent (hl : ReachLocal α ι) {ε : ℝ} (he : 0 < ε)
    (hn : searchThreshold ε ≤ n) (h : (d:ℝ) ≤ (n:ℝ)^(1-ε))
    (hι : Fintype.card ι = n) (hM : M.E = Set.univ) (hr : rk M Set.univ = n)
    (hg : HighGirth M n d) (hc : ∀ i, M.IsBase {x | c x = i}) : Solved M c :=
  reach_almost_linear hl (h.trans (search_comparison he hn)) hι hM hr hg hc

end Rota.Girth
