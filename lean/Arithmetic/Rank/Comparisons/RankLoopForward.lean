import Arithmetic.Rank.Comparisons.RankLoopAdjoint
import Arithmetic.Rank.Comparisons.RankLoopIntertwine

/-! The adjunction preserves Hom order against every two-loop probe. -/
namespace RankLoop
noncomputable section
open Module
variable {K : Type*} [Field K] {U V Y : Type} [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V] [Fintype Y]

variable (A : Fin 3 → Matrix V U K) (X : Pair Y K)

def assemble (p : U → Track Y K) (q : V → Track Y K) : Matrix Y (Slots U V) K :=
  Matrix.of fun y j => Sum.elim p q j.2 j.1 y

omit [Fintype U] [DecidableEq U] [DecidableEq V] in
theorem weight (p : Test A (probe X)) (u : U) :
    weighted A (fun v => (p.val.2 v).val) u = (p.val.1 u).val.2 := by
  funext i
  have hi := congrArg (Sink X).subtype (p.property i u)
  rw [map_sum] at hi
  simp only [map_smul] at hi
  exact hi

def adjoint (p : Test A (probe X)) : Hom (embed A) X := by
  let M := assemble (fun u => (p.val.1 u).val.1) (fun v => (p.val.2 v).val)
  refine ⟨M,intertwine.mpr ⟨fun u => ?_,fun v => (p.val.2 v).property⟩⟩
  change Valid X 1 (p.val.1 u).val.1 (weighted A (fun v => (p.val.2 v).val) u)
  rw [weight]
  exact (p.val.1 u).property.1

def unadjoint (M : Hom (embed A) X) : Test A (probe X) := by
  let q : V → Sink X := fun v => ⟨_,(intertwine.mp M.property).2 v⟩
  let p : U → Source X := fun u => ⟨(col M.val (.inl u),weighted A (fun v => (q v).val) u),
    (intertwine.mp M.property).1 u,fun i => (Sink X).sum_mem fun v _ =>
      (Sink X).smul_mem _ (q v).property⟩
  refine ⟨(p,q),fun i u => ?_⟩
  change ∑ v, A i v u • q v = probe X i (p u)
  apply (Sink X).injective_subtype
  rw [map_sum]
  simp only [map_smul]
  rfl

def equivalence : Test A (probe X) ≃ₗ[K] Hom (embed A) X where
  toFun := adjoint A X
  map_add' p q := by
    apply Subtype.ext
    ext y ⟨j,u|v⟩ <;> rfl
  map_smul' a p := by
    apply Subtype.ext
    ext y ⟨j,u|v⟩ <;> rfl
  invFun := unadjoint A X
  left_inv p := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    funext u
    apply Subtype.ext
    exact Prod.ext rfl (weight A X p u)
  right_inv M := by
    apply Subtype.ext
    ext y ⟨j,u|v⟩ <;> rfl

theorem forward {A B : Fin 3 → Matrix V U K} (h : RankHom.Order A B) :
    Order (embed A) (embed B) := by
  intro n X
  rw [← (equivalence A X).finrank_eq,← (equivalence B X).finrank_eq]
  exact test_order (probe X) h

end
end RankLoop
