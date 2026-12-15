import Arithmetic.Bases.Reserves.RiverHall
import Arithmetic.Bases.Arrays.RotaRegularMatch
import Arithmetic.Bases.Arrays.RotaZero

/-!
# Rota's basis conjecture at girth greater than 63/64 of rank

Every labelled subset of size at most n-d is assumed independent.
No representability assumption is needed. The proof uses a request
tree with joint sampling of a cell and its two descendant plans.
-/
noncomputable section
namespace Rota.Girth.River
open Pivot

variable {α ι : Type*} [Fintype α] [Fintype ι] {n d : ℕ}
    {M : Matroid α} {c : α → ι}

theorem linear (hbig : 64*d ≤ n) (hι : Fintype.card ι = n)
    (hM : M.E = Set.univ) (hr : rk M Set.univ = n) (hg : HighGirth M n d)
    (hc : ∀ i, M.IsBase {x | c x = i}) : Solved M c := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · exact zero_deficit hι hM hr hg hc
  have hb (i : ι) : (Regular.part Set.univ c i).ncard = n := by
    simpa only [Regular.part,Set.mem_univ,true_and] using base_sizes hM hr (hc i)
  have hα : Fintype.card α = n^2 := by
    simpa only [Set.ncard_univ,Nat.card_eq_fintype_card,hι,sq] using Regular.total hb

  obtain ⟨D,hmass⟩ := planting hd hbig hι hα hM hr hc
  have h : Broad M D.P n d := ⟨⟨⟨hd,by omega,by omega⟩,hι,hM,hr,hg,D.thin⟩,hbig,hα⟩
  obtain ⟨X,hX⟩ := exists_best M D.P D.layout
  obtain ⟨L,hL⟩ := h.choices hX hmass
  exact h.finish hL ⟨hX.layout,fun _ _ _ ↦ rfl,
    fun Y hY hf ↦ hX.max Y hY (fixes_chain hX.fixed hf)⟩

/-- Expanded form with distinct labels and an explicit bijection. -/
theorem linear_girth (M : Matroid α) (c : α → ι)
    (hbig : 64*d ≤ n) (hι : Fintype.card ι = n) (hM : M.E = Set.univ)
    (hr : (M.eRk Set.univ).toNat = n)
    (hg : ∀ X : Set α, X.ncard ≤ n-d → M.Indep X)
    (hc : ∀ i, M.IsBase {x | c x = i}) :
    ∃ A : ι → ι → α, Function.Bijective (Function.uncurry A) ∧
      (∀ i j, c (A i j) = i) ∧ (∀ j, M.IsBase (Set.range fun i => A i j)) := by
  obtain ⟨A,⟨h₁,h₂⟩,h₃⟩ := linear (M:=M) (c:=c) hbig hι hM hr hg hc
  exact ⟨A,h₁,h₂,h₃⟩

end Rota.Girth.River
