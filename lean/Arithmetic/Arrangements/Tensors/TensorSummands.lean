import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Excluding full-support indecomposable summands

This proves the compression and Fitting argument in Theorem 12.8 for
arrangements over an arbitrary division ring. It suffices to have one
label on which a sum of endomorphisms acts as the identity, provided
each term kills some label. The terms may kill different labels.
The construction of these endomorphisms on tensor products is separate.
-/

namespace TensorSummands

open LinearMap

variable {K I V W : Type*} [DivisionRing K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- An arrangement does not split along any nontrivial complementary pair. -/
def Indecomposable (X : I → Submodule K V) : Prop :=
  ∀ U T : Submodule K V, IsCompl U T →
    (∀ i x, x ∈ X i → ∃ u ∈ U, u ∈ X i ∧ ∃ t ∈ T, t ∈ X i ∧ u + t = x) →
    U = ⊥ ∨ T = ⊥

/-- Every label has a nonzero vector. -/
def Full (X : I → Submodule K V) : Prop := ∀ i, ∃ x ∈ X i, x ≠ 0

/-- A morphism respects each of the given subspaces. -/
def Maps (X : I → Submodule K V) (Y : I → Submodule K W) (f : V →ₗ[K] W) : Prop :=
  ∀ i x, x ∈ X i → f x ∈ Y i

variable {X : I → Submodule K V} {Y : I → Submodule K W}

/-- A retraction in the category of arrangements. -/
def Summand (Y : I → Submodule K W) (X : I → Submodule K V) : Prop :=
  ∃ (s : W →ₗ[K] V) (p : V →ₗ[K] W),
    Maps Y X s ∧ Maps X Y p ∧ ∀ y, p (s y) = y

theorem Maps.pow {f : Module.End K V} (hf : Maps X X f) (n : ℕ) :
    Maps X X (f ^ n) := by
  induction n with
  | zero =>
    intro i x hx
    simpa using hx
  | succ n ih =>
    intro i x hx
    rw [pow_succ', Module.End.mul_apply]
    exact hf i _ (ih i x hx)

section Finite

variable [FiniteDimensional K V]

/-- Fitting decomposition respects every invariant label simultaneously. -/
theorem fitting_split {f : Module.End K V} (hf : Maps X X f)
    (h : IsCompl (ker f) (range f)) (i : I) (x : V) (hx : x ∈ X i) :
    ∃ u ∈ ker f, u ∈ X i ∧ ∃ t ∈ range f, t ∈ X i ∧ u + t = x := by
  let T := range f ⊓ X i
  have ht : ∀ z ∈ T, f z ∈ T := fun z hz => ⟨mem_range_self f z, hf i z hz.2⟩
  have hinj : Function.Injective (f.restrict ht) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    apply Subtype.ext
    exact Submodule.disjoint_def.mp h.disjoint z.val
      (show f z.val = 0 from congrArg Subtype.val hz) z.property.1
  obtain ⟨t, he⟩ := LinearMap.surjective_of_injective hinj
    (⟨f x, mem_range_self f x, hf i x hx⟩ : T)
  have htx : f t.val = f x := congrArg Subtype.val he
  exact ⟨x - t.val, by rw [mem_ker, map_sub, htx, sub_self],
    (X i).sub_mem hx t.property.2, t.val, t.property.1, t.property.2, sub_add_cancel _ _⟩

/-- A noninjective endomorphism of an indecomposable arrangement is nilpotent. -/
theorem Indecomposable.nilpotent (h : Indecomposable X)
    {f : Module.End K V} (hf : Maps X X f) (hn : ¬ Function.Injective f) :
    ∃ n : ℕ, f ^ n = 0 := by
  obtain ⟨n, hc, hp⟩ := (f.eventually_isCompl_ker_pow_range_pow.and
    (Filter.eventually_ge_atTop 1)).exists
  rcases h _ _ hc (fitting_split (hf.pow n) hc) with hk | hr
  · have hi := LinearMap.ker_eq_bot.mp hk
    cases n with
    | zero => exact (Nat.not_succ_le_zero _ hp).elim
    | succ n =>
      exact (hn (fun a b hab => hi (by rw [pow_succ, Module.End.mul_apply,
        Module.End.mul_apply, hab]))).elim
  · exact ⟨n, LinearMap.range_eq_bot.mp hr⟩

/-- An injective endomorphism restricts to an automorphism on each label. -/
theorem Maps.inverse {f : Module.End K V} (hf : Maps X X f)
    (hi : Function.Injective f) :
    Maps X X (LinearEquiv.ofInjectiveEndo f hi).symm.toLinearMap := by
  intro i x hx
  have inj : Function.Injective (f.restrict (hf i)) := by
    intro a b hab
    exact Subtype.ext (hi (congrArg Subtype.val hab))
  obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective inj (⟨x,hx⟩ : X i)
  let e := LinearEquiv.ofInjectiveEndo f hi
  have he : e z.val = x := congrArg Subtype.val hz
  change e.symm x ∈ X i
  rw [← he, e.symm_apply_apply]
  exact z.property

/-- Subtracting a noninjective endomorphism preserves invertibility. -/
theorem Indecomposable.sub_injective (h : Indecomposable X)
    {g f : Module.End K V} (hg : Maps X X g) (hi : Function.Injective g)
    (hf : Maps X X f) (hn : ¬ Function.Injective f) :
    Function.Injective ⇑(g - f) := by
  let e := LinearEquiv.ofInjectiveEndo g hi
  let a := e.symm.toLinearMap.comp f
  have ha : Maps X X a := fun i x hx => hg.inverse hi i _ (hf i x hx)
  obtain ⟨n, hn'⟩ := h.nilpotent ha (fun hinj => hn (fun _ _ he =>
    hinj (congrArg e.symm he)))
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have he : e x = f x := sub_eq_zero.mp hx
  have hfix : a x = x := by
    change e.symm (f x) = x
    rw [← he, e.symm_apply_apply]
  have iter (k : ℕ) : (a ^ k) x = x := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, hfix]
  simpa [hn'] using (iter n).symm

end Finite

/-- Endomorphisms preserving every label and killing at least one. -/
def Kills (X : I → Submodule K V) (f : Module.End K V) : Prop :=
  Maps X X f ∧ ∃ i, ∀ x ∈ X i, f x = 0

/-- All finite sums of such maps. Negatives of generators are generators. -/
def ideal (X : I → Submodule K V) : AddSubgroup (Module.End K V) :=
  AddSubgroup.closure {f | Kills X f}

theorem mem_ideal {f : Module.End K V} (hf : Kills X f) : f ∈ ideal X :=
  AddSubgroup.subset_closure hf

theorem ideal_maps {f : Module.End K V} (hf : f ∈ ideal X) : Maps X X f := by
  induction hf using AddSubgroup.closure_induction with
  | mem _ hf => exact hf.1
  | zero => exact fun i _ _ => (X i).zero_mem
  | add _ _ _ _ ha hb =>
    exact fun i x hx => (X i).add_mem (ha i x hx) (hb i x hx)
  | neg _ _ ha => exact fun i x hx => (X i).neg_mem (ha i x hx)

theorem mul_mem_ideal {e f : Module.End K V} (he : Maps X X e)
    (hf : f ∈ ideal X) : e * f ∈ ideal X := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨hh,i,hi⟩ := hf
    exact mem_ideal ⟨fun k x hx => he k _ (hh k x hx),
      i, fun x hx => by rw [Module.End.mul_apply, hi x hx, map_zero]⟩
  | zero => rw [mul_zero]; exact (ideal X).zero_mem
  | add _ _ _ _ ha hb => rw [mul_add]; exact (ideal X).add_mem ha hb
  | neg _ _ ha => rw [mul_neg]; exact (ideal X).neg_mem ha

/-- Ordered products of corrections are again the identity modulo the ideal. -/
theorem correction_product (l : List (Module.End K V)) (hl : ∀ e ∈ l, e ∈ ideal X) :
    1 - (l.map (fun e => 1 - e)).prod ∈ ideal X := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have he := hl e List.mem_cons_self
    have hr := ih (fun f h => hl f (List.mem_cons_of_mem _ h))
    have hm : Maps X X (1 - e) :=
      fun i x hx => (X i).sub_mem hx (ideal_maps he i x hx)
    simp only [List.map_cons, List.prod_cons]
    have ht := (ideal X).add_mem he (mul_mem_ideal hm hr)
    rwa [mul_sub, mul_one, ← add_sub_assoc, add_sub_cancel] at ht

/-- Compressing an element of the ideal to a full-support indecomposable
always gives a noninjective endomorphism, even if the killed label varies. -/
theorem compression [FiniteDimensional K W] [Nonempty I]
    (hy : Indecomposable Y) (hfull : Full Y)
    {s : W →ₗ[K] V} {p : V →ₗ[K] W} (hs : Maps Y X s) (hp : Maps X Y p)
    {f : Module.End K V} (hf : f ∈ ideal X) :
    ¬ Function.Injective ⇑(p.comp (f.comp s)) := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨_,i,hi⟩ := hf
    obtain ⟨y, hmem, hne⟩ := hfull i
    intro hinj
    exact hne (hinj (by simp only [comp_apply, hi _ (hs i y hmem), map_zero]))
  | zero =>
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨y, _, hne⟩ := hfull i
    intro hinj
    exact hne (hinj (by simp))
  | add f g hf hg ha hb =>
    rw [add_comp, comp_add]
    intro hinj
    have hm : Maps Y Y (p.comp (f.comp s) + p.comp (g.comp s)) := by
      intro i x hx
      exact (Y i).add_mem (hp i _ (ideal_maps hf i _ (hs i x hx)))
        (hp i _ (ideal_maps hg i _ (hs i x hx)))
    have hmg : Maps Y Y (p.comp (g.comp s)) :=
      fun i x hx => hp i _ (ideal_maps hg i _ (hs i x hx))
    have hh := hy.sub_injective hm hinj hmg hb
    rw [add_sub_cancel_right] at hh
    exact ha hh
  | neg f _ ha =>
    rw [neg_comp, comp_neg]
    intro hinj
    exact ha (fun a b he => hinj (by rw [neg_apply, neg_apply, he]))

/-- The compression of a correction is bijective on the summand. -/
theorem correction_bijective [FiniteDimensional K W] [Nonempty I]
    (hy : Indecomposable Y) (hfull : Full Y)
    {s : W →ₗ[K] V} {p : V →ₗ[K] W} (hs : Maps Y X s) (hp : Maps X Y p)
    (hps : ∀ y, p (s y) = y)
    {F : Module.End K V} (hF : 1 - F ∈ ideal X) :
    Function.Bijective ⇑(p.comp (F.comp s)) := by
  have hn := compression hy hfull hs hp hF
  have hm : Maps Y Y (p.comp ((1 - F).comp s)) :=
    fun i x hx => hp i _ (ideal_maps hF i _ (hs i x hx))
  have hi := hy.sub_injective (g := 1) (fun _ _ h => h)
    (fun _ _ h => h) hm hn
  have he : 1 - p.comp ((1 - F).comp s) = p.comp (F.comp s) := by
    ext y
    simp only [sub_apply, Module.End.one_apply, comp_apply, map_sub, hps, sub_sub_cancel]
  rw [he] at hi
  exact ⟨hi, LinearMap.surjective_of_injective hi⟩

/-- The vanishing step only needs the lifted identity for a single label. -/
theorem exclude_summand [FiniteDimensional K W] (i : I)
    {f : Module.End K V} (hf : f ∈ ideal X) (hfix : ∀ x ∈ X i, f x = x)
    (hy : Indecomposable Y) (hfull : Full Y) : ¬ Summand Y X := by
  rintro ⟨s,p,hs,hp,hps⟩
  letI : Nonempty I := ⟨i⟩
  have hF : 1 - (1 - f) ∈ ideal X := by rwa [sub_sub_cancel]
  have hi := (correction_bijective hy hfull hs hp hps hF).1
  obtain ⟨y, hmem, hne⟩ := hfull i
  apply hne
  apply hi
  simp only [comp_apply, sub_apply, Module.End.one_apply, hfix _ (hs i y hmem),
    sub_self, map_zero]

/-- Finite-sum version of the vanishing criterion. -/
theorem exclude_of_sum [FiniteDimensional K W] {J : Type*} (i : I) (S : Finset J)
    (f : J → Module.End K V) (hf : ∀ j ∈ S, Kills X (f j))
    (hfix : ∀ x ∈ X i, ∑ j ∈ S, f j x = x)
    (hy : Indecomposable Y) (hfull : Full Y) : ¬ Summand Y X := by
  apply exclude_summand i ((ideal X).sum_mem (fun j hj => mem_ideal (hf j hj))) _ hy hfull
  intro x hx
  rw [sum_apply]
  exact hfix x hx

end TensorSummands
