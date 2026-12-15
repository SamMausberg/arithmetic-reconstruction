import Arithmetic.Bases.Exchanges.RotaRouteData
import Arithmetic.Bases.Arrays.RotaEquitable
import Arithmetic.Bases.LabelledGirth.RotaGirthLayout

/-!
# The zero-deficit case with arbitrary multiplicities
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

theorem proper_layout (hι : Fintype.card ι = n)
    (hrow : ∀ i, (fiber c i).ncard = n)
    (huniq : ∀ x y, c x = c y → p x = p y → x = y) :
    ∃ X, Layout c X ∧ Clean p X := by
  have hb (i : ι) : (Regular.part Set.univ c i).ncard = n := by
    simpa only [Regular.part,Set.mem_univ,true_and] using hrow i
  have hα : Fintype.card α = n^2 := by
    simpa only [Set.ncard_univ,Nat.card_eq_fintype_card,hι,sq] using Regular.total hb
  let q : α → Set.range p := Set.rangeFactorization p
  letI : Finite (Set.range p) := (Set.finite_range p).to_subtype
  have hcls (u : Unit) (b : Set.range p) : {x | () = u ∧ q x = b}.ncard ≤ n := by
    have hi : Set.InjOn c {x | () = u ∧ q x = b} := fun x hx y hy e =>
      huniq x y e (congrArg Subtype.val (hx.2.trans hy.2.symm))
    rw [← Set.ncard_image_of_injOn hi]
    apply le_trans (Set.ncard_le_ncard (Set.subset_univ _))
    rw [Set.ncard_univ,Nat.card_eq_fintype_card,hι]
  obtain ⟨g,hg,_,hc⟩ := Rota.equitable c (fun _ => ()) q n (fun _ => n) hrow
    (by rintro ⟨⟩; simp [Set.ncard_univ,Nat.card_eq_fintype_card,hα,sq]) hcls
  let e := Fintype.equivFinOfCardEq hι
  have hex (i j : ι) : ∃ x : α, c x = i ∧ g x = e j := (hg i).surjOn (Set.mem_univ _)
  choose X hX hY using hex
  have hu : Function.Bijective (Function.uncurry X) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by rw [Fintype.card_prod,hι,hα,sq]⟩
    rintro ⟨i,j⟩ ⟨i',j'⟩ he
    change X i j = X i' j' at he
    exact Prod.ext ((hX _ _).symm.trans ((congrArg c he).trans (hX _ _)))
      (e.injective ((hY _ _).symm.trans ((congrArg g he).trans (hY _ _))))
  refine ⟨X,⟨hu,hX⟩,?_⟩
  intro j i i' he
  have hq : q (X i' j) = q (X i j) := Subtype.ext (Eq.symm he)
  have he' : X i j = X i' j := hc () (q (X i j)) ⟨rfl,rfl⟩ ⟨rfl,hq⟩
    ((hY i j).trans (hY i' j).symm)
  exact (hX _ _).symm.trans ((congrArg c he').trans (hX _ _))

theorem uniform (hι : Fintype.card ι = n) (hM : M.E = Set.univ) (hr : rk M Set.univ = n)
    (hc : ∀ i, M.IsBase {x | c x = i})
    (huniq : ∀ x y, c x = c y → p x = p y → x = y)
    (hh : ∀ A, Set.InjOn p A → A.ncard ≤ n → M.Indep A) : Solved M c := by
  obtain ⟨X,hX,hcl⟩ := proper_layout hι (fun i => base_sizes hM hr (hc i)) huniq
  refine ⟨X,hX,fun j => ?_⟩
  have hcard : (col X j).ncard = n := by
    rw [col,Set.ncard_range_of_injective (layout_inj hX j),Nat.card_eq_fintype_card,hι]
  have hI := hh _ (hcl.injOn j) hcard.le
  apply hI.isBase_of_eRk_ge (Set.toFinite _)
  rw [M.eRank_def,hM,← eRk_cast,hr,← eRk_cast,rk_of_indep hI,hcard]

end Rota.Girth.Route
