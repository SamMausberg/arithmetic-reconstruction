import Arithmetic.Rank.Pairs.RankTwistBasic
import Arithmetic.Arrangements.Orbits.OrbitAffine

/-! Taking the external sum with an arbitrary fixed pair preserves Hom order. -/
noncomputable section
namespace RankTwist
open RankLoop RankHom Orbit.Words
open scoped Matrix Kronecker
variable {D K Y Z : Type} [Field K]

def liftTest (T : Option (Fin 2) → Matrix Y Z K) :
    Option (Fin 2) → Matrix (Fin 3 × Y) (Fin 3 × Z) K
  | none => (1 : Matrix (Fin 3) (Fin 3) K) ⊗ₖ T none + root K 0 ⊗ₖ T (some 0) +
    root K 1 ⊗ₖ T (some 1)
  | some i => (1 : Matrix (Fin 3) (Fin 3) K) ⊗ₖ T (some i)

variable [Fintype D] [DecidableEq D] [Fintype Z]

theorem affine_rank (M : Pair D K) (T : Option (Fin 2) → Matrix Y Z K) :
    (pencil (affine (twist M)) T).rank = (pencil (affine M) (liftTest T)).rank := by
  let e (Y : Type) := (Equiv.prodCongr (Equiv.prodComm (Fin 3) D) (Equiv.refl Y)).trans
    (Equiv.prodAssoc D (Fin 3) Y)
  have h : Matrix.reindex (e Y) (e Z) (pencil (affine (twist M)) T) =
      pencil (affine M) (liftTest T) := by
    ext ⟨x,i,y⟩ ⟨u,j,z⟩
    change pencil (affine (twist M)) T ((i,x),y) ((j,u),z) = _
    simp [pencil,Fintype.sum_option,Fin.sum_univ_two,affine,linearWord,value,
      liftTest,twist,Matrix.one_apply,Prod.mk.injEq]
    by_cases hij : i = j <;> by_cases hxu : x = u <;> simp [hij,hxu]
    ring
  rw [←h,Matrix.rank_reindex]

theorem forward {M N : Pair D K} (h : RankLoop.Order M N) :
    RankLoop.Order (twist M) (twist N) := by
  apply (Orbit.Words.equivalence _ _).mpr
  intro Y Z _ _ T
  rw [affine_rank,affine_rank]
  exact (Orbit.Words.equivalence _ _).mp h _ _ _

end RankTwist
