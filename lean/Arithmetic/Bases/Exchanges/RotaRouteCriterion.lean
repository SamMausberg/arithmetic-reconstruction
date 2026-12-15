import Arithmetic.Bases.Exchanges.RotaRoutePlant
import Arithmetic.Bases.Exchanges.RotaRouteClean
import Arithmetic.Bases.Exchanges.RotaRouteUniform
import Arithmetic.Bases.Exchanges.RotaRouteFinish
import Arithmetic.Bases.Exchanges.RotaTreeFourAllocation
import Arithmetic.Bases.Exchanges.RotaTreeRepeated

/-!
# Routed square packing from local support
-/
noncomputable section
namespace Rota.Girth.Route

open Set Matroid Pivot
open scoped Classical

variable {α β ι : Type*} {M : Matroid α} {c : α → ι} {p : α → β}
    {X Y Z U V : ι → ι → α} {P Q : ι → ι → Prop} {n d μ : ℕ}
    {i j k l m a r s t : ι} {S T E : Set ι} {H : Set α} {x y z : α}

variable [Fintype ι]

def LocalSupport (α β ι : Type*) [Fintype α] [Fintype ι] : Prop :=
  ∀ {n d μ : ℕ} {M : Matroid α} {c : α → ι} {p : α → β}
    {P : ι → ι → Prop} {X : ι → ι → α}
    {W : Set α}, Data M c p P n d μ W → Clean p X → Guard M P W X → Four.Reserve M c P X n d →
    ∃ L B, Four.Support M c P (Clean p) X n L B

theorem solve [Fintype α] {W : Set α} (hs : LocalSupport α β ι) (hbig : 100000000*d ≤ n)
    (hμ : 5*μ ≤ n ∨ d = 0) (hι : Fintype.card ι = n) (hM : M.E = Set.univ)
    (hr : rk M Set.univ = n) (hc : ∀ i, M.IsBase {x | c x = i})
    (hmult : ∀ b, {x | p x = b}.ncard ≤ μ)
    (huniq : ∀ x y, c x = c y → p x = p y → x = y)
    (hpar : ∀ x y, p x = p y → x ∈ M.closure {y})
    (hW : ∀ i, (W ∩ {x | c x = i}).ncard ≤ d)
    (hh : ∀ A, Set.InjOn p A → M.Indep (A ∩ W) → A.ncard ≤ n-d → M.Indep A) : Solved M c := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · have he : W = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      have hn := (Set.ncard_pos (Set.toFinite (W ∩ {y | c y = c x}))).mpr ⟨x,hx,rfl⟩
      exact hn.not_ge (hW (c x))
    subst W
    exact uniform hι hM hr hc huniq (fun A hi => hh A hi (by simp))
  obtain ⟨A,P,hA,hf,hD,hguard,hR⟩ := plant_routed hd hbig (hμ.resolve_right hd.ne')
    hι hM hr hc hmult huniq hpar hW hh
  obtain ⟨Y,hY,hy,hg⟩ := hD.exists_clean hA hf
  obtain ⟨X,hX⟩ := optimum M P hY hy
  obtain ⟨R⟩ := hR X hX.layout hX.clean (fixes_chain hg hX.fixed)
  obtain ⟨L,B,h⟩ := hs hD hX.clean
    (hguard.update hA hX.layout (fixes_chain hg hX.fixed)) R
  exact h.finish (Four.allocation ι) hι hD.large hX.layout hX.clean
    (fun Z hZ hz hf => hX.max Z hZ hz (fixes_chain hX.fixed hf))


end Rota.Girth.Route
