import Arithmetic.Rank.Expansion.RankExpanderGraph
import Arithmetic.Rank.Expansion.RankExpanderVariational

/-!
Rank centralizers lift along every filter, including ultrafilters, for
families having a uniform Hilbert--Schmidt gap at the finite levels.
-/

noncomputable section
namespace RankExpander
open Finset Module Filter Topology

variable {α ι : Type*} [Fintype ι] [Nonempty ι]
variable {V : α → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, InnerProductSpace ℂ (V j)]
  [∀ j, FiniteDimensional ℂ (V j)]

def nrk {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (A : End ℂ W) : ℝ := (rk A : ℝ) / finrank ℂ W

theorem lift_rank_centralizer {U : ∀ j, ι → End ℂ (V j)}
    (hu : ∀ j i x, ‖U j i x‖ = ‖x‖) {κ : ℝ} (hk : 0 < κ) (hg : ∀ j, Gap (U j) κ)
    (A : ∀ j, End ℂ (V j)) (F : Filter α)
    (h : ∀ i, Tendsto (fun j => nrk (A j * U j i - U j i * A j)) F (𝓝 0)) :
    ∃ B : ∀ j, End ℂ (V j), (∀ j i, Commute (B j) (U j i)) ∧
      Tendsto (fun j => nrk (A j - B j)) F (𝓝 0) := by
  choose B hB he using fun j => rank_commutant (hu j) hk (hg j) (A j)
  refine ⟨B,hB,?_⟩
  let r := fun i j => nrk (A j * U j i - U j i * A j)
  have ht : Tendsto (fun j => ∑ i, r i j) F (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finset_sum (f := r) (a := fun _ => 0) univ
      (fun i _ => h i)
  have ht' : Tendsto (fun j => (∑ i, r i j) / (κ * Fintype.card ι)) F (𝓝 0) := by
    simpa using ht.div_const (κ * Fintype.card ι)
  refine squeeze_zero (fun j => by unfold nrk; positivity) ?_ ht'
  intro j
  have hp : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ (mul_pos hk hp),mul_comm]
  simp only [r,nrk,← sum_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (he j) (Nat.cast_nonneg _)

end RankExpander
