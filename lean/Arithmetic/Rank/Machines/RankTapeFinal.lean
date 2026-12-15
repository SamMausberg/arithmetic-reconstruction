import Arithmetic.Rank.Machines.RankTapeClassification

/-!
A single finite graph with primitive-recursive exact characteristic
values and an eventually decreasing, noncomputable normalized limit.
No computable choice of a single prime index at each precision works
even eventually.
-/
namespace RankUniversal.Tape
open Filter Graphs Graphs.Strict
noncomputable section

def Misses (g : GraphInput) (x : ℝ) :=
  ∀ f : ℕ → ℕ, Computable f → ∀ N, ∃ i ≥ N, 1/4^i < |gap g (f i)-x|

theorem misses {x : ℝ} (hx : 0 ≤ x) (h : ¬ ComputableReal x)
    {g : GraphInput} (hg : Effective.{0} g) : Misses g x := by
  obtain ⟨q,hq,he⟩ := hg.nonnegative_gaps
  intro f hf N
  by_contra! hn
  apply h
  refine ⟨fun i => q (f (i+N)),hq.to_comp.comp (hf.comp
    (Primrec.nat_add.to_comp.comp Computable.id (Computable.const N))),?_⟩
  intro i
  rw [he]
  have hu := hn (i+N) (by omega)
  have hr : (1:ℝ)/4^(i+N) ≤ 1/4^i :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  refine le_trans ?_ hr
  rcases le_total 0 (gap g (f (i+N))) with hp|hp
  · rwa [max_eq_right hp]
  · rw [max_eq_left hp,zero_sub,abs_neg,abs_of_nonneg hx]
    linarith only [hp,(abs_le.mp hu).1]

namespace Halting

theorem single_graph :
    ∃ g : GraphInput, Spectrum g x ∧ Falling g ∧ UpperCE x ∧ ¬LowerCE x ∧
      ¬ComputableReal x ∧ Misses g x := by
  have hl : 0 ≤ x := (by norm_num : (0:ℝ) ≤ 1/6).trans lower_bound
  have hh : x < 1 := (upper_bound 0).trans_lt (by norm_num [upper,mass,sum,num])
  obtain ⟨g,hg,hf⟩ := (upper_classification hl hh).mp upper_ce
  exact ⟨g,hg,hf,upper_ce,not_lower_ce,uncomputable,misses hl uncomputable hg.1⟩

end Halting

end
end RankUniversal.Tape
