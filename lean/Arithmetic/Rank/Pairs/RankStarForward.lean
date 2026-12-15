import Arithmetic.Rank.Pairs.RankStarBasic
import Arithmetic.Arrangements.Orbits.OrbitAffine

/-! Every tensor-product test of a frame is an affine pencil. -/
noncomputable section
namespace RankStar
open RankLoop Orbit.Words RankHom
variable {D K Y Z : Type} [Field K]

def affineTest (T : Fin 5 → Matrix Y Z K) :
    Option (Fin 2) → Matrix (Y ⊕ Y) (Fin 5 × Z) K
  | none => Matrix.of fun y p =>
    Sum.elim (fun u => if p.1 = 1 then 0 else T p.1 u p.2)
      (fun u => if p.1 = 1 ∨ p.1 = 2 then T p.1 u p.2 else 0) y
  | some i => Matrix.of fun y p =>
    Sum.elim (fun _ => 0) (fun u => if p.1.val = i.val+3 then T p.1 u p.2 else 0) y

variable [Fintype D] [DecidableEq D] [Fintype Y] [Fintype Z]

omit [Fintype Y] in
theorem affine_rank (M : Pair D K) (T : Fin 5 → Matrix Y Z K) :
    d (frame M) T = (pencil (affine M) (affineTest T)).rank := by
  let e := (Equiv.sumProdDistrib D D Y).trans (Equiv.prodSumDistrib D Y Y).symm
  let f := (Equiv.prodCongr (Equiv.prodComm (Fin 5) D) (Equiv.refl Z)).trans
    (Equiv.prodAssoc D (Fin 5) Z)
  have h : Matrix.reindex e f (pencil (bundle (frame M)) T) =
      pencil (affine M) (affineTest T) := by
    ext ⟨x,y|y⟩ ⟨u,i,z⟩
    · change pencil (bundle (frame M)) T (.inl x,y) ((i,u),z) = _
      rw [pencil_apply]
      fin_cases i <;> simp [frame,pencil,Fintype.sum_option,Fin.sum_univ_two,
        affine,linearWord,value,affineTest]
    · change pencil (bundle (frame M)) T (.inr x,y) ((i,u),z) = _
      rw [pencil_apply]
      fin_cases i <;> simp [frame,pencil,Fintype.sum_option,Fin.sum_univ_two,
        affine,linearWord,value,affineTest]
  rw [←h,Matrix.rank_reindex]
  rfl

theorem forward {M N : Pair D K} (h : RankLoop.Order M N) (T : Fin 5 → Matrix Y Z K) :
    d (frame N) T ≤ d (frame M) T := by
  rw [affine_rank,affine_rank]
  exact (Orbit.Words.equivalence _ _).mp h _ _ _

theorem frame_order {M N : Pair D K} (h : RankLoop.Order M N) :
    RankHom.Order (square M) (square N) := by
  apply (order_iff _ _).mpr
  intro Y Z _ _ T
  unfold square
  rw [pad_rank,pad_rank]
  exact forward h T

omit [DecidableEq D] in
theorem dominates {A B : Arrangement D K} (h : RankHom.Order (pad A) (pad B)) :
    Dominates A B := by
  intro Y _ _ T _
  rw [←pad_rank,←pad_rank]
  exact (order_iff _ _).mp h _ _ _

end RankStar
