import Arithmetic.Foundations.Coordinates.Maps18

/-!
# Recovery from tests subject to spanning constraints

A test may be required to span on every set in a specified family of
retained labels. These sets need not have the same cardinality. The choice
of all complements of at most j labels gives the deletion test in Paper 6.
-/

noncomputable section

namespace Survival19

open Module Maps18
universe u
variable {ι γ k : Type*} [Field k] {E V W : Type u}
  [AddCommGroup E] [Module k E] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- Each prescribed set of remaining labels spans. -/
def Survives (K : γ → Set ι) (D : ι → Subspace k E) : Prop :=
  ∀ t, (⨆ i : K t, D i.val) = ⊤

variable (K : γ → Set ι)

/-- One step of the decreasing iteration. -/
def step (A : ι → Subspace k V) : Subspace k V →o Subspace k V where
  toFun U := ⨅ t, ⨆ i : K t, U ⊓ A i.val
  monotone' := by
    intro U U' h
    exact iInf_mono fun _ => iSup_mono fun _ => inf_le_inf_right _ h

/-- The largest ambient subspace whose induced arrangement survives. -/
def part (A : ι → Subspace k V) : Subspace k V := OrderHom.gfp (step K A)

def labels (A : ι → Subspace k V) : ι → Subspace k (part K A) :=
  fun i => (A i).comap (part K A).subtype

theorem part_fixed (A : ι → Subspace k V) (t : γ) :
    (⨆ i : K t, part K A ⊓ A i.val) = part K A := by
  refine le_antisymm (iSup_le fun _ => inf_le_left) ?_
  have h : part K A ≤ (step K A) (part K A) := (OrderHom.map_gfp _).ge
  exact h.trans (iInf_le (fun t => ⨆ i : K t, part K A ⊓ A i.val) t)

theorem labels_survive (A : ι → Subspace k V) : Survives K (labels K A) := by
  intro t
  apply Submodule.map_injective_of_injective (part K A).subtype_injective
  simp only [Submodule.map_iSup, labels, Submodule.map_comap_eq, Submodule.range_subtype,
    Submodule.map_subtype_top, part_fixed]

theorem quotient_survives {D : ι → Subspace k E} (hd : Survives K D)
    (L : Subspace k E) : Survives K (quotient D L) := by
  intro t
  exact spanning_quotient (D := fun i : K t => D i.val) (hd t) L

/-- The image of a surviving list is contained in the largest such part. -/
theorem image_le {D : ι → Subspace k E} (hd : Survives K D) (A : ι → Subspace k V)
    (f : hom D A) : LinearMap.range f.val ≤ part K A := by
  apply (step K A).le_gfp
  apply le_iInf
  intro t
  calc
    LinearMap.range f.val = (⨆ i : K t, D i.val).map f.val := by
      rw [hd t, Submodule.map_top]
    _ = ⨆ i : K t, (D i.val).map f.val := Submodule.map_iSup _ _
    _ ≤ ⨆ i : K t, LinearMap.range f.val ⊓ A i.val := by
      apply iSup_mono
      intro i x hx
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
      exact ⟨⟨y, rfl⟩, f.property i.val y hy⟩

/-- Morphisms from a surviving source factor uniquely through the surviving part. -/
def factor {D : ι → Subspace k E} (hd : Survives K D) (A : ι → Subspace k V) :
    hom D A ≃ₗ[k] hom D (labels K A) where
  toFun f := ⟨f.val.codRestrict (part K A) (fun x => image_le K hd A f ⟨x, rfl⟩),
              fun i x hx => f.property i x hx⟩
  invFun g := ⟨(part K A).subtype.comp g.val, fun i x hx => g.property i x hx⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- In a finite field, it suffices to test up to the dimensions of the two
surviving parts. Taking K to index arbitrary erasure patterns is allowed. -/
theorem restricted_tests_iff [Finite k] [FiniteDimensional k V] [FiniteDimensional k W]
    (A : ι → Subspace k V) (B : ι → Subspace k W) {d : ℕ}
    (ha : finrank k (part K A) ≤ d) (hb : finrank k (part K B) ≤ d) :
    (∀ (X : Type u) [AddCommGroup X] [Module k X] [FiniteDimensional k X]
      (D : ι → Subspace k X), Survives K D → finrank k X ≤ d →
      finrank k (hom D A) = finrank k (hom D B)) ↔
    ∃ e : part K A ≃ₗ[k] part K B, ∀ i, (labels K A i).map e.toLinearMap = labels K B i := by
  constructor
  · intro h
    have ht : ∀ (X : Type u) [AddCommGroup X] [Module k X] [FiniteDimensional k X]
        (D : ι → Subspace k X), Survives K D → finrank k X ≤ d →
        finrank k (hom D (labels K A)) = finrank k (hom D (labels K B)) := by
      intro X _ _ _ D hd hX
      exact (factor K hd A).finrank_eq.symm.trans
        ((h X D hd hX).trans (factor K hd B).finrank_eq)
    apply iso_of_quotient_tests
    · intro L
      exact ht _ _ (quotient_survives K (labels_survive K A) L) (L.finrank_quotient_le.trans ha)
    · intro L
      exact ht _ _ (quotient_survives K (labels_survive K B) L) (L.finrank_quotient_le.trans hb)
  · rintro ⟨e, he⟩ X _ _ _ D hd _
    exact (factor K hd A).finrank_eq.trans
      ((hom_dim_eq D _ _ e he).trans (factor K hd B).finrank_eq.symm)

end Survival19
