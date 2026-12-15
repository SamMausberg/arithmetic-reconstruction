import Arithmetic.Bases.Arrays.RotaMarked
import Arithmetic.Bases.Exchanges.RotaRouteReserve
import Arithmetic.Bases.Exchanges.RotaRouteFlex
import Arithmetic.Bases.Arrays.RotaRegularMatch

/-!
# A planted layout with both row and column bounds
-/
noncomputable section
namespace Rota.Girth.Route

open Set Matroid Pivot
open scoped Classical

variable {α β ι : Type*} {M : Matroid α} {c : α → ι} {p : α → β}
    {X Y Z U V : ι → ι → α} {P Q : ι → ι → Prop} {n d μ : ℕ}
    {i j k l m a r s t : ι} {S T E : Set ι} {H : Set α} {x y z : α}

variable [Fintype ι]

variable [Fintype α]

theorem plant_routed {W : Set α} (hd : 0 < d) (hbig : 100000000*d ≤ n) (hμ : 5*μ ≤ n)
    (hι : Fintype.card ι = n) (hM : M.E = Set.univ) (hr : rk M Set.univ = n)
    (hc : ∀ i, M.IsBase {x | c x = i}) (hmult : ∀ b, {x | p x = b}.ncard ≤ μ)
    (huniq : ∀ x y, c x = c y → p x = p y → x = y)
    (hpar : ∀ x y, p x = p y → x ∈ M.closure {y})
    (hW : ∀ i, (W ∩ {x | c x = i}).ncard ≤ d)
    (hh : ∀ A, Set.InjOn p A → M.Indep (A ∩ W) → A.ncard ≤ n-d → M.Indep A) :
    ∃ A P, Layout c A ∧ (∀ j, M.Indep {x | ∃ i, P i j ∧ A i j = x}) ∧
      Data M c p P n d μ W ∧ Guard M P W A ∧ ∀ X, Layout c X → Clean p X → fixes A P X →
        Nonempty (Four.Reserve M c P X n d) := by
  have hb (i : ι) : (Regular.part Set.univ c i).ncard = n := by
    simpa only [Regular.part,Set.mem_univ,true_and] using base_sizes hM hr (hc i)
  have hα : Fintype.card α = n^2 := by
    simpa only [Set.ncard_univ,Nat.card_eq_fintype_card,hι,sq] using Regular.total hb
  have hp : 5*d*(1000004*n) ≤ n^2 := by
    rw [sq,show 5*d*(1000004*n) = 5000020*d*n by ring]
    exact Nat.mul_le_mul_right n (by omega)
  obtain ⟨S⟩ := marked_batches _ hp hW hd (by omega) hι hα hM hr hc
  obtain ⟨D⟩ := Marked.existence S hι hM hr hc
  have h : Data M c p D.P n d μ W :=
    ⟨hd,hbig,hμ,hι,hα,hM,hr,hmult,huniq,hpar,hh,D.thin,D.rigid⟩
  have hw := Guard.of_prescribed D.layout D.marked D.clean
  refine ⟨D.A,D.P,D.layout,D.clean,h,hw,?_⟩
  intro X hX hcl hx
  refine ⟨⟨D.F,D.Z,hX,hι,hr,hd,hbig,D.closed,D.spread,D.mass,
    fun j _ => h.high_rank (D.ignored j),fun j H hfix => ?_,
    fun i l hf j => ?_,D.forbidden,fun j => ?_⟩⟩
  · apply D.full
    intro i hi
    rw [← hx i j hi]
    exact hfix i hi
  · rw [hx i l hf]
    exact D.labelled i l hf j
  · exact (h.nonflex_count hX hcl (hw.update D.layout hX hx) j).trans (by omega)

end Rota.Girth.Route
