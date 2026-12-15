import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# What survives a tensor power?

The linear extension step, the zero-intersection splitting step, and the
order-theoretic classification after reducing to the local success test.
The induction on tensor powers and realization by concrete circuits and
axes are proved in the paper, not assumed here as Lean theorems.
-/

namespace Tensor18

section Forms

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- In the extension test take S to be the sum of the other spaces
and L the sum of their intersections with U. -/
theorem extension_iff (U S L : Subspace K V) (hL : L ≤ U) :
    U ⊓ S ≤ L ↔
    ∀ f : Module.Dual K U, (∀ x : U, x.val ∈ L → f x = 0) →
      ∃ g : Module.Dual K V, (∀ x ∈ S, g x = 0) ∧ g.comp U.subtype = f := by
  rw [← Subspace.dualAnnihilator_le_dualAnnihilator_iff,
      Subspace.dualAnnihilator_inf_eq]
  constructor
  · intro h f hf
    obtain ⟨a, ha⟩ := LinearMap.exists_extend f
    have hal : a ∈ L.dualAnnihilator := by
      apply (Submodule.mem_dualAnnihilator a).mpr
      intro x hx
      have hx' := hf ⟨x, hL hx⟩ hx
      rw [← ha] at hx'
      exact hx'
    obtain ⟨b, hb, g, hg, hsum⟩ := Submodule.mem_sup.mp (h hal)
    refine ⟨g, (Submodule.mem_dualAnnihilator g).mp hg, ?_⟩
    rw [← ha, ← hsum]
    ext x
    change g x.val = b x.val + g x.val
    rw [(Submodule.mem_dualAnnihilator b).mp hb x.val x.property, zero_add]
  · intro h a ha
    obtain ⟨g, hg, hcomp⟩ := h (a.comp U.subtype)
      (fun x hx => (Submodule.mem_dualAnnihilator a).mp ha x.val hx)
    refine Submodule.mem_sup.mpr ⟨a - g, ?_, g,
      (Submodule.mem_dualAnnihilator g).mpr hg, sub_add_cancel a g⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro x hx
    exact sub_eq_zero.mpr (LinearMap.congr_fun hcomp ⟨x, hx⟩).symm

/-- When no opponent survives on the first block of a dual word,
its last factor splits into terms that individually kill an opponent. -/
theorem split_last_form {ι : Type*} [Finite ι] (P : ι → Subspace K V)
    (h : (⨅ i, P i) = ⊥) (f : Module.Dual K V) :
    ∃ b : ι →₀ Module.Dual K V,
      (∀ i, ∀ x ∈ P i, b i x = 0) ∧ b.sum (fun _ v => v) = f := by
  have hf : f ∈ ⨆ i, (P i).dualAnnihilator := by
    rw [← Subspace.dualAnnihilator_iInf_eq, h, Submodule.dualAnnihilator_bot]
    exact Submodule.mem_top
  obtain ⟨b, hb, hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ f).mp hf
  exact ⟨b, fun i => (Submodule.mem_dualAnnihilator _).mp (hb i), hs⟩

end Forms
end Tensor18

namespace Tensor18

/-- Applied to the inclusion poset of label sets of size at least three.
The predicates are nonzero intersection and existence of a common basis. -/
structure Profile (P : Type*) [Preorder P] where
  face : P → Prop
  coord : P → Prop
  face_down : ∀ {j k}, j ≤ k → face k → face j
  coord_down : ∀ {j k}, j ≤ k → coord k → coord j

namespace Profile
variable {P : Type*} [Preorder P]

def good (a : Profile P) (j : P) : Prop := a.face j ∧ a.coord j

/-- Local criterion from Theorem 1.1. The second argument is used once. -/
def works (a b : Profile P) : Prop :=
  ∀ j, a.face j → b.coord j ∧ (b.face j → a.coord j)

def axis (j : P) : Profile P where
  face k := k ≤ j
  coord _ := True
  face_down h q := le_trans h q
  coord_down _ _ := trivial

def circuit (j : P) : Profile P where
  face _ := False
  coord k := ¬j ≤ k
  face_down _ q := q
  coord_down h q t := q (le_trans t h)

theorem circuit_read (a : Profile P) (j : P) :
    ¬ works a (circuit j) ↔ a.face j := by
  constructor
  · intro h
    by_contra q
    apply h
    intro k hk
    exact ⟨fun t => q (a.face_down t hk), False.elim⟩
  · intro h q
    exact (q j h).1 le_rfl

theorem axis_read (a : Profile P) (j : P) :
    (a.face j ∧ works a (axis j)) ↔ a.good j := by
  constructor
  · rintro ⟨h, q⟩
    exact ⟨h, (q j h).2 le_rfl⟩
  · rintro ⟨h, q⟩
    exact ⟨h, fun _ _ => ⟨trivial, fun t => a.coord_down t q⟩⟩

theorem classified (a b : Profile P) :
    (∀ x, works a x ↔ works b x) ↔
      (∀ j, a.face j ↔ b.face j) ∧ (∀ j, a.good j ↔ b.good j) := by
  constructor
  · intro h
    have f (j : P) : a.face j ↔ b.face j := by
      rw [← circuit_read, ← circuit_read, h]
    refine ⟨f, fun j => ?_⟩
    rw [← axis_read, ← axis_read, f, h]
  · rintro ⟨f, g⟩ x
    constructor
    · intro h j hj
      have ha := (f j).mpr hj
      exact ⟨(h j ha).1, fun hx => ((g j).mp ⟨ha, (h j ha).2 hx⟩).2⟩
    · intro h j hj
      have hb := (f j).mp hj
      exact ⟨(h j hb).1, fun hx => ((g j).mpr ⟨hb, (h j hb).2 hx⟩).2⟩

end Profile
end Tensor18
