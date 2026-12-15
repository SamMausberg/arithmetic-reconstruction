import Arithmetic.Arrangements.Orbits.CommuteBasic

/-! The quadratic recovery works without imposing relations on
the common summand. -/
noncomputable section
namespace Orbit.Radical
open RankLoop Virtual
def recovery : Recovery where
  pull := pull
  map f M i := by simp only [pull,Matrix.map_mul]
  commute := by
    intro R D _ _ _ M N p h i
    rw [pull,pull,←Matrix.mul_assoc,h,Matrix.mul_assoc,h,Matrix.mul_assoc]
  add M N i := by simp only [pull,plus,Matrix.fromBlocks_multiply]; simp
  power M k i := by simp only [pull,copies,← Matrix.blockDiagonal_mul]

theorem inactive (K U V : Type) [Field K] [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] :
    ∃ z : Cls K, ∀ A : Fin 3 → Matrix V U K,
      cl (matrixRep (pull (encode A))) = cl (matrixRep A) + z := by
  let f : U → Layer U V := fun u => .inl (0,u)
  let g : V → Layer U V := fun v => .inr v
  obtain ⟨n,s,sl,sr⟩ := split_index f (by intro a b; simp [f])
  obtain ⟨m,t,tl,tr⟩ := split_index g (by intro a b; simp [g])
  let Z : Fin 3 → Matrix (Fin m) (Fin n) K := fun _ => 0
  refine ⟨cl (matrixRep Z),fun A => ?_⟩
  rw [cl_reindex (pull (encode A)) s t,← cl_plus]
  apply congrArg (fun X => cl (matrixRep X))
  funext i
  rw [recover]
  have hz (a : Layer U V) (b : Fin n) : corner (A i) a (s.symm (.inr b)) = 0 := by
    have h := sr b
    generalize s.symm (.inr b) = j at *
    rcases j with ⟨j,u⟩|w
    · have hj : j ≠ 0 := by rintro rfl; exact h ⟨u,rfl⟩
      cases a <;> simp [corner,hj]
    · cases a <;> rfl
  have hv (a : Fin m) (b : Layer U V) : corner (A i) (t.symm (.inr a)) b = 0 := by
    have h := tr a
    generalize t.symm (.inr a) = j at *
    rcases j with ⟨j,u⟩|w
    · cases b <;> rfl
    · exact (h ⟨w,rfl⟩).elim
  ext (v|a) (u|b)
  · simp [sl,tl,corner,f,g,plus]
  · exact hz _ _
  · exact hv _ _
  · exact hv _ _

end Orbit.Radical
