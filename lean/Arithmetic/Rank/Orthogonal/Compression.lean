import Arithmetic.Rank.Fittings.SelectorCost
import Arithmetic.Rank.Fittings.TestKernel
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# A corner and the corresponding corner of the inverse

An invertible completion can have arbitrary prescribed corners on both
sides. In particular they can be adjoints even when the completed map
is not unitary. A test of the compressed kernel loses precisely the
rank in this case. The last theorem bounds the loss for inexact tests.
-/

namespace RankGap.Orthogonal
open Module LinearMap Selector
noncomputable section

section Completion
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def complete (X Y : End K V) : End K (V × V) where
  toFun z := (X z.1 + z.2, z.1 - Y (X z.1 + z.2))
  map_add' z w := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
    apply Prod.ext <;> dsimp <;> abel
  map_smul' a z := by
    apply Prod.ext <;> simp [map_smul,smul_add,smul_sub]

theorem undo (X Y : End K V) (v : V × V) :
    complete Y X (complete X Y v) = v := by
  change (Y (X v.1 + v.2) + (v.1 - Y (X v.1 + v.2)),
    X v.1 + v.2 - X (Y (X v.1 + v.2) + (v.1 - Y (X v.1 + v.2)))) = v
  rw [add_sub_cancel,add_sub_cancel_left]

def completion (X Y : End K V) : (V × V) ≃ₗ[K] (V × V) :=
  { complete X Y with
    invFun := complete Y X
    left_inv := undo X Y
    right_inv := undo Y X }

theorem corners (X Y : End K V) :
    ∃ B : (V × V) ≃ₗ[K] (V × V), (∀ x, (B (x,0)).1 = X x) ∧
      (∀ x, (B.symm (x,0)).1 = Y x) :=
  ⟨completion X Y, fun x => add_zero (X x), fun x => add_zero (Y x)⟩

end Completion

section Test
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def corner (ι : V →ₗ[K] W) (π : W →ₗ[K] V) (B : W ≃ₗ[K] W) :=
  π ∘ₗ B.toLinearMap ∘ₗ ι

def column (ι : V →ₗ[K] W) (B : W ≃ₗ[K] W) (x : V) := (ι x, B (ι x))
def readPair (π : W →ₗ[K] V) (B : W ≃ₗ[K] W) (y : W × W) := π y.1 + π (B.symm y.2)

theorem column_test (ι : V →ₗ[K] W) (π : W →ₗ[K] V) (B : W ≃ₗ[K] W) (x : V) :
    π (column ι B x).2 = 0 ↔ x ∈ ker (corner ι π B) := Iff.rfl

theorem negative_graph (π : W →ₗ[K] V) (B : W ≃ₗ[K] W) (x : W) :
    readPair π B (x,-B x) = 0 := by
  simp [readPair]

theorem pairing (ι : V →ₗ[K] W) (π : W →ₗ[K] V) (B : W ≃ₗ[K] W)
    (h : ∀ x, π (ι x) = x) (x : V) :
    readPair π B (column ι B x) = x+x := by
  simp [readPair,column,h]

theorem row_test (ι : V →ₗ[K] W) (π : W →ₗ[K] V) (B : W ≃ₗ[K] W)
    (L : End K V) :
    (∀ x, L (readPair π B (0,ι x)) = 0) ↔ (∀ x, L (corner ι π B.symm x) = 0) := by
  simp [readPair,corner]

end Test

open scoped InnerProductSpace

theorem cost_of_adjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (C D : End ℂ E) (h : ∀ x y, ⟪C x,y⟫_ℂ = ⟪x,D y⟫_ℂ)
    (d : ℕ) : Paired C D d ↔ finrank ℂ (range C) ≤ d := by
  have hi : ker C ⊓ range D = ⊥ := by
    apply bot_unique
    rintro x ⟨hx,y,hy⟩
    have he := h x y
    rw [show C x = 0 from hx,inner_zero_left,hy] at he
    exact (inner_self_eq_zero.mp he.symm : x = 0)
  rw [paired_iff,hi,finrank_bot,add_zero]

/-- The dimension of an inexact test space is controlled by the nullity
of the corner, the selector error and the number of spare coordinates. -/
theorem inexact {K V U W D : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup W] [Module K W] [AddCommGroup D] [Module K D]
    (ι : V →ₗ[K] W) (π : W →ₗ[K] V) (B : W ≃ₗ[K] W)
    (X : U →ₗ[K] V) (Y : U →ₗ[K] W) (S : U →ₗ[K] D)
    (hy : ∀ x, π (Y x) = 0) (inj : ∀ x, X x = 0 → Y x = 0 → S x = 0 → x = 0) :
    finrank K U + finrank K (range (corner ι π B)) ≤ finrank K V +
      finrank K (range (Y - B.toLinearMap ∘ₗ ι ∘ₗ X)) + finrank K (range S) := by
  let F := Y - B.toLinearMap ∘ₗ ι ∘ₗ X
  let E := ker F ⊓ ker S
  have eq (x : E) : Y x = B (ι (X x)) := sub_eq_zero.mp x.property.1
  have hi : Function.Injective (X.domRestrict E) := by
    rw [← ker_eq_bot,ker_eq_bot']
    intro x hx
    have h : X x = 0 := hx
    exact Subtype.ext (inj x h (by rw [eq,h,map_zero,map_zero]) x.property.2)
  have hr : range (X.domRestrict E) ≤ ker (corner ι π B) := by
    rintro _ ⟨x,rfl⟩
    change π (B (ι (X x))) = 0
    rw [← eq,hy]
  have hd := Submodule.finrank_mono hr
  rw [finrank_range_of_inj hi] at hd
  have h1 := intersect_cost (ker F) S
  have h2 := finrank_range_add_finrank_ker F
  have h3 := finrank_range_add_finrank_ker (corner ι π B)
  unfold E at hd
  change finrank K U + _ ≤ _ + finrank K (range F) + _
  omega

end
end RankGap.Orthogonal
