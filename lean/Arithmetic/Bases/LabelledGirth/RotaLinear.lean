import Arithmetic.Bases.Exchanges.RotaTreeSolve
import Arithmetic.Bases.Exchanges.RotaTreeAllocation
import Arithmetic.Bases.Exchanges.RotaTreeSparse
import Arithmetic.Bases.LabelledGirth.RotaGirthSeeds
import Arithmetic.Bases.LabelledGirth.RotaGirthPlanted
import Arithmetic.Bases.Arrays.RotaRegularMatch
import Arithmetic.Bases.Arrays.RotaZero

/-!
# Rota's basis conjecture at a linear girth deficit
The parameter d is the difference between rank and the largest size
through which every subset of the array is independent.
-/
noncomputable section
namespace Rota.Girth
open Pivot

variable {α ι : Type*} [Fintype α] [Fintype ι] {n d : ℕ}
    {M : Matroid α} {c : α → ι}

theorem linear (hbig : 100000*d ≤ n) (hι : Fintype.card ι = n)
    (hM : M.E = Set.univ) (hr : rk M Set.univ = n) (hg : HighGirth M n d)
    (hc : ∀ i, M.IsBase {x | c x = i}) : Solved M c := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · exact zero_deficit hι hM hr hg hc
  have hb (i : ι) : (Regular.part Set.univ c i).ncard = n := by
    simpa only [Regular.part,Set.mem_univ,true_and] using base_sizes hM hr (hc i)
  have hα : Fintype.card α = n^2 := by
    simpa only [Set.ncard_univ,Nat.card_eq_fintype_card,hι,sq] using Regular.total hb
  have hp : 4*d*(1001*n) ≤ n^2 := by
    rw [sq,show 4*d*(1001*n) = 4004*d*n by ring]
    exact Nat.mul_le_mul_right n (by omega)
  obtain ⟨S⟩ := seed_of_size hd (by decide : 0 < 4) (by omega) hp hι hα hM hr hc
  obtain ⟨D⟩ := plant hι hM hr hc S
  have hs : Large M D.P n d := ⟨⟨hd,le_rfl,by omega,by omega⟩,hι,hM,hr,hg,D.thin⟩
  refine solve_planting (n:=n) (d:=d) (P:=D.P) (allocation ι) D.layout ?_
  intro X hX
  refine ⟨⟨hM,fun hy _ => hs.repair_many hy,fun hy _ => hs.flex_helper hα hy⟩,?_⟩
  refine ⟨⟨D.F,D.Z,hX.layout,hι,hr,hd,hbig,D.closed,D.spread,
    fun j => ?_,fun j H hsize => ?_,fun j H hfix => ?_,
    fun i l hf j => ?_,D.forbidden,fun j => ?_⟩⟩
  · have := D.size j
    omega
  · obtain ⟨U,hU,hu⟩ := Set.exists_subset_card_eq ((Nat.sub_le n d).trans hsize)
    rw [← hu, ← rk_of_indep (hg U hu.le)]
    exact rk_mono M (hU.trans Set.diff_subset)
  · apply Power.spanning hM hr D j
    intro i hi
    rw [← hX.fixed i j hi]
    exact hfix i hi
  · rw [hX.fixed i l hf]
    exact D.labelled i l hf j
  · exact (hs.nonflex_count hα hX.layout j).trans (by omega)

/-- Expanded form with distinct labels and an explicit bijection. -/
theorem linear_girth (M : Matroid α) (c : α → ι)
    (hbig : 100000*d ≤ n) (hι : Fintype.card ι = n) (hM : M.E = Set.univ)
    (hr : (M.eRk Set.univ).toNat = n)
    (hg : ∀ X : Set α, X.ncard ≤ n-d → M.Indep X)
    (hc : ∀ i, M.IsBase {x | c x = i}) :
    ∃ A : ι → ι → α, Function.Bijective (Function.uncurry A) ∧
      (∀ i j, c (A i j) = i) ∧ (∀ j, M.IsBase (Set.range fun i => A i j)) := by
  obtain ⟨A,⟨h₁,h₂⟩,h₃⟩ := linear (M:=M) (c:=c) hbig hι hM hr hg hc
  exact ⟨A,h₁,h₂,h₃⟩

end Rota.Girth
