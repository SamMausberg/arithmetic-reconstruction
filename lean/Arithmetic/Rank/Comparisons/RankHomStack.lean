import Arithmetic.Rank.Comparisons.RankHomCode
import Arithmetic.Rank.Operators.RankRatioBasic

/-!
A probe representation X is the same as an arbitrary vertical stack of
matrices. A test tuple T is an arbitrary horizontal stack, transposed.
The range of one can be prescribed to be the kernel of the other.
-/
namespace RankHom
open Module LinearMap
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] {ι W Y Z : Type} [Fintype ι]
  [Fintype W] [Fintype Y] [Fintype Z]

def stacked (X : ι → Matrix Y W K) : (W → K) →ₗ[K] (ι × Y → K) :=
  (Matrix.of fun p w => X p.1 p.2 w).mulVecLin

def tested (T : ι → Matrix Y Z K) : (ι × Y → K) →ₗ[K] (Z → K) :=
  (Matrix.of fun z p => T p.1 p.2 z).mulVecLin

omit [Fintype ι] [Fintype Y] in
theorem stacked_apply (X : ι → Matrix Y W K) (p : W → K) (i : ι) (y : Y) :
    stacked X p (i,y) = ∑ w, X i y w * p w := rfl

omit [Fintype Z] in
theorem tested_apply (T : ι → Matrix Y Z K) (q : ι × Y → K) (z : Z) :
    tested T q z = ∑ i, ∑ y, T i y z * q (i,y) :=
  Fintype.sum_prod_type _

def Aligned (X : ι → Matrix Y W K) (T : ι → Matrix Y Z K) :=
  range (stacked X) = ker (tested T)

theorem project {E : Type*} [AddCommGroup E] [Module K E] (S : Submodule K E) :
    ∃ p : E →ₗ[K] E, range p = S ∧ ker (LinearMap.id - p) = S := by
  obtain ⟨f,hf⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  let p := S.subtype.comp f
  have fix (x : E) (hx : x ∈ S) : p x = x := by
    have hh : f x = (⟨x,hx⟩ : S) :=
      congrArg (fun g : S →ₗ[K] S => g ⟨x,hx⟩) hf
    exact congrArg S.subtype hh
  refine ⟨p,?_,?_⟩
  · exact le_antisymm (fun _ ⟨x,hx⟩ => hx ▸ (f x).2) (fun x hx => ⟨x,fix x hx⟩)
  · ext x
    rw [mem_ker,sub_apply,id_apply,sub_eq_zero]
    exact ⟨fun h => h.symm ▸ (show p x ∈ S from (f x).2),fun hx => (fix x hx).symm⟩

omit [Fintype Z] in
theorem align_forward (X : ι → Matrix Y W K) :
    ∃ T : ι → Matrix Y (ι × Y) K, Aligned X T := by
  classical
  obtain ⟨p,_,hp⟩ := project (range (stacked X))
  let D := LinearMap.id - p
  let T (i : ι) : Matrix Y (ι × Y) K :=
    Matrix.of fun y z => D.toMatrix' z (i,y)
  have he : tested T = D := Matrix.toLin'_toMatrix' D
  exact ⟨T,by rw [Aligned,he]; exact hp.symm⟩

omit [Fintype W] [Fintype Z] in
theorem align_backward (T : ι → Matrix Y Z K) :
    ∃ r, ∃ X : ι → Matrix Y (Fin r) K, Aligned X T := by
  classical
  let n := Fintype.card (ι × Y)
  let e : (Fin n → K) ≃ₗ[K] (ι × Y → K) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [n])
  obtain ⟨p,hp,_⟩ := project (ker (tested T))
  let D := p.comp e.toLinearMap
  let X (i : ι) : Matrix Y (Fin n) K := Matrix.of fun y z => D.toMatrix' (i,y) z
  have he : stacked X = D := Matrix.toLin'_toMatrix' D
  exact ⟨n,X,by rw [Aligned,he]; exact (range_comp_of_range_eq_top p (range_eq_top.mpr e.surjective)).trans hp⟩

end
end RankHom
