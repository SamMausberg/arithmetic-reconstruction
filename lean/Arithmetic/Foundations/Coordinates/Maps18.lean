import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

/-!
# Recovering a labelled arrangement from dimensions of spaces of maps

We count maps with a prescribed kernel by downward induction on the lattice of
subspaces. The two sources and their quotients suffice. We also give the
dimension bound when using all spanning sources of bounded dimension.
-/

namespace Maps18

open Module

section Counting

variable {P X Y : Type*} [PartialOrder P] [Finite P] [Finite X] [Finite Y]

private def partition (f : X → P) (p : P) :
    {x // p ≤ f x} ≃ Σ q : {q // p ≤ q}, {x // f x = q.val} where
  toFun x := ⟨⟨f x.val, x.property⟩, x.val, rfl⟩
  invFun x := ⟨x.2.val, x.2.property.symm ▸ x.1.property⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨q, hq⟩, ⟨x, hx⟩⟩
    change f x = q at hx
    subst q
    rfl

/-- Counts above every threshold determine counts at each point. -/
theorem exact_counts (f : X → P) (g : Y → P)
    (h : ∀ p, Nat.card {x // p ≤ f x} = Nat.card {y // p ≤ g y}) (p : P) :
    Nat.card {x // f x = p} = Nat.card {y // g y = p} := by
  classical
  induction p using WellFoundedGT.induction with
  | ind p ih =>
    letI : Fintype {q // p ≤ q} := Fintype.ofFinite _
    let t : {q // p ≤ q} := ⟨p, le_rfl⟩
    have e := h p
    rw [Nat.card_congr (partition f p), Nat.card_congr (partition g p),
        Nat.card_sigma, Nat.card_sigma,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ t),
        ← Finset.add_sum_erase _ (fun q => Nat.card {y // g y = q.val})
          (Finset.mem_univ t)] at e
    have es : (∑ q ∈ Finset.univ.erase t, Nat.card {x // f x = q.val}) =
        ∑ q ∈ Finset.univ.erase t, Nat.card {y // g y = q.val} := by
      apply Finset.sum_congr rfl
      intro q hq
      exact ih q.val (lt_of_le_of_ne q.property
        (fun he => (Finset.mem_erase.mp hq).1 (Subtype.ext he.symm)))
    rw [es] at e
    exact Nat.add_right_cancel e

end Counting

variable {ι k E V W : Type*} [Field k]
  [AddCommGroup E] [Module k E] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- Morphisms preserve every labelled subspace. -/
def hom (D : ι → Subspace k E) (A : ι → Subspace k V) : Subspace k (E →ₗ[k] V) where
  carrier := {f | ∀ i, ∀ x ∈ D i, f x ∈ A i}
  zero_mem' := fun i _ _ => (A i).zero_mem
  add_mem' := fun hf hg i x hx => (A i).add_mem (hf i x hx) (hg i x hx)
  smul_mem' := fun a _ hf i x hx => (A i).smul_mem a (hf i x hx)

/-- Use image labels on a quotient, also when some labels collapse. -/
def quotient (D : ι → Subspace k E) (L : Subspace k E) : ι → Subspace k (E ⧸ L) :=
  fun i => (D i).map L.mkQ

theorem spanning_quotient {D : ι → Subspace k E} (hD : (⨆ i, D i) = ⊤)
    (L : Subspace k E) : (⨆ i, quotient D L i) = ⊤ := by
  unfold quotient
  rw [← Submodule.map_iSup, hD, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr L.mkQ_surjective

/-- Precomposition identifies maps from a quotient with maps killing L. -/
def quotientEquiv (D : ι → Subspace k E) (A : ι → Subspace k V) (L : Subspace k E) :
    hom (quotient D L) A ≃ {f : hom D A // L ≤ LinearMap.ker f.val} where
  toFun f :=
    ⟨⟨f.val.comp L.mkQ, fun i x hx =>
      f.property i _ (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)⟩,
      le_trans (le_of_eq L.ker_mkQ.symm) (LinearMap.ker_le_ker_comp L.mkQ f.val)⟩
  invFun f :=
    ⟨L.liftQ f.val.val f.property, by
      intro i y hy
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
      exact f.val.property i x hx⟩
  left_inv := by
    intro f
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := L.mkQ_surjective y
    rfl
  right_inv f := Subtype.ext (Subtype.ext (L.liftQ_mkQ f.val.val f.property))


/-- Postcomposition with a labelled equivalence preserves all map dimensions. -/
theorem hom_dim_eq (D : ι → Subspace k E) (A : ι → Subspace k V) (B : ι → Subspace k W)
    (e : V ≃ₗ[k] W) (he : ∀ i, (A i).map e.toLinearMap = B i) :
    finrank k (hom D A) = finrank k (hom D B) := by
  let u : hom D A ≃ₗ[k] hom D B := {
    toFun := fun f => ⟨e.toLinearMap.comp f.val, by
      intro i x hx
      rw [← he i]
      exact Submodule.mem_map.mpr ⟨_, f.property i x hx, rfl⟩⟩
    invFun := fun g => ⟨e.symm.toLinearMap.comp g.val, by
      intro i x hx
      have hy := g.property i x hx
      rw [← he i, Submodule.map_equiv_eq_comap_symm] at hy
      exact hy⟩
    map_add' := fun _ _ => Subtype.ext (LinearMap.ext fun _ => e.map_add _ _)
    map_smul' := fun _ _ => Subtype.ext (LinearMap.ext fun _ => e.map_smul _ _)
    left_inv := fun _ => Subtype.ext (LinearMap.ext fun _ => e.symm_apply_apply _)
    right_inv := fun _ => Subtype.ext (LinearMap.ext fun _ => e.apply_symm_apply _) }
  exact u.finrank_eq

variable [FiniteDimensional k E] [FiniteDimensional k V] [FiniteDimensional k W]

/-- The dimension test for D/L counts all maps whose kernel contains L. -/
theorem containing_kernel (D : ι → Subspace k E) (A : ι → Subspace k V)
    (L : Subspace k E) :
    Nat.card {f : hom D A // L ≤ LinearMap.ker f.val} =
      Nat.card k ^ finrank k (hom (quotient D L) A) := by
  rw [← Nat.card_congr (quotientEquiv D A L), Module.natCard_eq_pow_finrank (K := k)]

section FiniteField

variable [Finite k]

/-- Inverting these counts recovers the multiplicity of every kernel. -/
theorem count_kernel (D : ι → Subspace k E) (A : ι → Subspace k V) (B : ι → Subspace k W)
    (h : ∀ L, finrank k (hom (quotient D L) A) = finrank k (hom (quotient D L) B))
    (L : Subspace k E) :
    Nat.card {f : hom D A // LinearMap.ker f.val = L} =
      Nat.card {g : hom D B // LinearMap.ker g.val = L} := by
  letI : Finite E := Module.finite_of_finite k
  letI : Finite (Submodule k E) :=
    Finite.of_injective (fun p : Submodule k E => (p : Set E)) SetLike.coe_injective
  letI : Finite (hom D A) := Module.finite_of_finite k
  letI : Finite (hom D B) := Module.finite_of_finite k
  apply exact_counts (fun f : hom D A => LinearMap.ker f.val)
      (fun g : hom D B => LinearMap.ker g.val) _ L
  intro P
  rw [containing_kernel, containing_kernel, h P]

/-- The identity on the source contributes to the zero-kernel count. -/
theorem injection (A : ι → Subspace k V) (B : ι → Subspace k W)
    (h : ∀ L, finrank k (hom (quotient A L) A) = finrank k (hom (quotient A L) B)) :
    ∃ f : hom A B, Function.Injective f.val := by
  letI : Finite (hom A A) := Module.finite_of_finite k
  letI : Nonempty {f : hom A A // LinearMap.ker f.val = ⊥} :=
    ⟨⟨⟨LinearMap.id, fun _ _ hx => hx⟩, LinearMap.ker_eq_bot.mpr Function.injective_id⟩⟩
  have hpos : 0 < Nat.card {g : hom A B // LinearMap.ker g.val = ⊥} := by
    rw [← count_kernel A A B h]
    exact Nat.card_pos
  obtain ⟨f, hf⟩ := (Nat.card_pos_iff.mp hpos).1
  exact ⟨f, LinearMap.ker_eq_bot.mp hf⟩

/-- Only the quotients of the two targets are needed as test objects. -/
theorem iso_of_quotient_tests (A : ι → Subspace k V) (B : ι → Subspace k W)
    (hA : ∀ L, finrank k (hom (quotient A L) A) = finrank k (hom (quotient A L) B))
    (hB : ∀ L, finrank k (hom (quotient B L) A) = finrank k (hom (quotient B L) B)) :
    ∃ e : V ≃ₗ[k] W, ∀ i, (A i).map e.toLinearMap = B i := by
  letI : Finite W := Module.finite_of_finite k
  obtain ⟨f, hf⟩ := injection A B hA
  obtain ⟨g, hg⟩ := injection B A (fun L => (hB L).symm)
  have fs : Function.Surjective f.val := by
    intro y
    obtain ⟨x, hx⟩ := Finite.surjective_of_injective (hf.comp hg) y
    exact ⟨g.val x, hx⟩
  refine ⟨LinearEquiv.ofBijective f.val ⟨hf, fs⟩, fun i => le_antisymm ?_ ?_⟩
  · exact Submodule.map_le_iff_le_comap.mpr (fun {x} hx => f.property i x hx)
  · intro y hy
    let u : B i → B i := fun z => ⟨f.val (g.val z.val),
      f.property i _ (g.property i _ z.property)⟩
    have hu : Function.Injective u := fun _ _ h =>
      Subtype.ext (hg (hf (congrArg Subtype.val h)))
    obtain ⟨x, hx⟩ := Finite.surjective_of_injective hu ⟨y, hy⟩
    exact Submodule.mem_map.mpr ⟨g.val x.val, g.property i _ x.property,
      congrArg Subtype.val hx⟩

end FiniteField

end Maps18

namespace Maps18

open Module

universe u
variable {ι k : Type*} [Field k] [Finite k]
  {V W : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- A bounded test family suffices for spanning arrangements over a finite field. -/
theorem bounded_tests_iff (A : ι → Subspace k V) (B : ι → Subspace k W)
    (ha : (⨆ i, A i) = ⊤) (hb : (⨆ i, B i) = ⊤)
    {d : ℕ} (hV : finrank k V ≤ d) (hW : finrank k W ≤ d) :
    (∀ (E : Type u) [AddCommGroup E] [Module k E] [FiniteDimensional k E]
      (D : ι → Subspace k E), (⨆ i, D i) = ⊤ → finrank k E ≤ d →
      finrank k (hom D A) = finrank k (hom D B)) ↔
      ∃ e : V ≃ₗ[k] W, ∀ i, (A i).map e.toLinearMap = B i := by
  constructor
  · intro h
    apply iso_of_quotient_tests A B
    · intro L
      exact h _ (quotient A L) (spanning_quotient ha L) (L.finrank_quotient_le.trans hV)
    · intro L
      exact h _ (quotient B L) (spanning_quotient hb L) (L.finrank_quotient_le.trans hW)
  · rintro ⟨e, he⟩ E _ _ _ D _ _
    exact hom_dim_eq D A B e he

end Maps18
