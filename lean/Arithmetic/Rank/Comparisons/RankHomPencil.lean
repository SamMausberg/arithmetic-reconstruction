import Arithmetic.Rank.Comparisons.RankHomStack

/-!
If X and T are aligned, the obstruction to extending Q to a morphism
A → X is exactly the transpose of the linear matrix pencil tested at T.
-/
namespace RankHom
open Module LinearMap
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] {ι U V W Y Z : Type} [Fintype ι]
  [Fintype U] [Fintype V] [Fintype W] [Fintype Y] [Fintype Z]

def pencil (A : ι → Matrix V U K) (T : ι → Matrix Y Z K) : Matrix (V × Y) (U × Z) K :=
  Matrix.of fun p q => ∑ i, A i p.1 q.1 * T i p.2 q.2

def pack (K : Type*) [Field K] (V Y : Type) :
    Matrix Y V K ≃ₗ[K] (V × Y → K) where
  toFun Q := fun p => Q p.2 p.1
  invFun f := Matrix.of fun y v => f (v,y)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def obstruction (A : ι → Matrix V U K) (T : ι → Matrix Y Z K) :
    Matrix Y V K →ₗ[K] (U × Z → K) :=
  (pencil A T)ᵀ.mulVecLin.comp (pack K V Y).toLinearMap

omit [Fintype U] [Fintype Z] in
theorem obstruction_apply (A : ι → Matrix V U K) (T : ι → Matrix Y Z K)
    (Q : Matrix Y V K) (u : U) (z : Z) :
    obstruction A T Q (u,z) =
      tested T (fun p => (Q * A p.1) p.2 u) z := by
  rw [tested_apply]
  change (∑ p : V × Y, (∑ i, A i p.1 u * T i p.2 z) * Q p.2 p.1) = _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem obstruction_rank (A : ι → Matrix V U K) (T : ι → Matrix Y Z K) :
    finrank K (range (obstruction A T)) = (pencil A T).rank := by
  rw [obstruction,range_comp_of_range_eq_top _
    (range_eq_top.mpr (pack K V Y).surjective),← Matrix.rank_transpose]
  rfl

def forget (A : ι → Matrix V U K) (X : ι → Matrix Y W K) :
    Hom A X →ₗ[K] Matrix Y V K := (LinearMap.snd K _ _).comp (Hom A X).subtype

omit [Fintype U] [Fintype Z] in
theorem exactness (A : ι → Matrix V U K) {X : ι → Matrix Y W K} {T : ι → Matrix Y Z K}
    (h : Aligned X T) : range (forget A X) = ker (obstruction A T) := by
  ext Q
  rw [mem_ker]
  have aux (q : Matrix Y V K) (u : U) :
      (fun p : ι × Y => (q * A p.1) p.2 u) ∈ range (stacked X) ↔
        ∀ z, obstruction A T q (u,z) = 0 := by
    rw [show range (stacked X) = ker (tested T) from h,mem_ker]
    simp only [obstruction_apply,funext_iff,Pi.zero_apply]
  constructor
  · rintro ⟨⟨⟨P,q⟩,hp⟩,rfl⟩
    funext ⟨u,z⟩
    apply (aux q u).mp _ z
    refine ⟨fun w => P w u,?_⟩
    funext ⟨i,y⟩
    change (X i * P) y u = (q * A i) y u
    exact congrArg (fun R : Matrix Y U K => R y u) (hp i).symm
  · intro hz
    choose p hp using fun u => (aux Q u).mpr (fun z => congrFun hz (u,z))
    let P : Matrix W U K := Matrix.of fun w u => p u w
    refine ⟨⟨(P,Q),?_⟩,rfl⟩
    intro i
    ext y u
    exact (congrFun (hp u) (i,y)).symm

end
end RankHom
