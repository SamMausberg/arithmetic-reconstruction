import Arithmetic.Rank.Decidability.RankStrictCompress

/-!
A selector is a single zero-one linear map. Its amplification leaves a matrix
factor intact. All definitions are independent of the field.
-/
namespace RankLinear
open RankGap.Transfer RankUniversal.Postfix

structure Selector (I J : Type*) where
  pick : J → J → Option (I × I)

namespace Selector
variable {I J L β K : Type*}

def amp [Zero K] (F : Selector I J) (X : Matrix (I × β) (I × β) K) :
    Matrix (J × β) (J × β) K :=
  Matrix.of fun u v => (F.pick u.1 v.1).elim 0 fun p => X (p.1,u.2) (p.2,v.2)

def linear (F : Selector I J) (β K : Type*) [Field K] :
    Matrix (I × β) (I × β) K →ₗ[K] Matrix (J × β) (J × β) K where
  toFun := F.amp
  map_add' X Y := by
    ext ⟨j,u⟩ ⟨k,v⟩
    simp only [amp,Matrix.of_apply,Matrix.add_apply]
    cases F.pick j k <;> simp
  map_smul' a X := by
    ext ⟨j,u⟩ ⟨k,v⟩
    simp only [amp,Matrix.of_apply,RingHom.id_apply,Matrix.smul_apply]
    cases F.pick j k <;> simp

def direct (F : Selector I J) (G : Selector I L) : Selector I (J ⊕ L) where
  pick
    | .inl i,.inl j => F.pick i j
    | .inr i,.inr j => G.pick i j
    | _,_ => none

def copies (F : Selector I J) (m : ℕ) : Selector I (Fin m × J) where
  pick i j := if i.1 = j.1 then F.pick i.2 j.2 else none

variable [Field K] [Fintype J] [Fintype L] [Fintype β]

theorem direct_rank (F : Selector I J) (G : Selector I L) (X : Matrix (I × β) (I × β) K) :
    ((F.direct G).amp X).rank = (F.amp X).rank + (G.amp X).rank := by
  let e := Equiv.sumProdDistrib J L β
  have h : Matrix.reindex e e ((F.direct G).amp X) =
      Matrix.fromBlocks (F.amp X) 0 0 (G.amp X) := by
    ext i j
    rcases i with ⟨i,k⟩|⟨i,k⟩ <;> rcases j with ⟨j,l⟩|⟨j,l⟩ <;> rfl
  rw [← Matrix.rank_reindex e e,h,NCPoly.rank_fromBlocks]

theorem copies_rank (F : Selector I J) (m : ℕ) (X : Matrix (I × β) (I × β) K) :
    ((F.copies m).amp X).rank = m * (F.amp X).rank := by
  induction m with
  | zero =>
    rw [zero_mul]
    apply Nat.eq_zero_of_le_zero
    simpa using Matrix.rank_le_card_height ((F.copies 0).amp X)
  | succ m ih =>
    let e : (J × β) ⊕ ((Fin m × J) × β) → (Fin (m+1) × J) × β :=
      Sum.elim (fun p => ((0,p.1),p.2)) (fun p => ((p.1.1.succ,p.1.2),p.2))
    have he : Function.Surjective e := by
      rintro ⟨⟨i,j⟩,v⟩
      refine Fin.cases ?_ (fun t => ?_) i
      · exact ⟨Sum.inl (j,v),rfl⟩
      · exact ⟨Sum.inr ((t,j),v),rfl⟩
    have h : ((F.copies (m+1)).amp X).submatrix e e =
        Matrix.fromBlocks (F.amp X) 0 0 ((F.copies m).amp X) := by
      ext i j
      rcases i with ⟨i,u⟩|⟨⟨r,i⟩,u⟩ <;> rcases j with ⟨j,v⟩|⟨⟨s,j⟩,v⟩ <;>
        simp [amp,copies,e,Ne.symm (Fin.succ_ne_zero _)]
    rw [← sampled_eq _ he he,h,NCPoly.rank_fromBlocks,ih,Nat.succ_mul,add_comm]

theorem rank_add (A B : Matrix J β K) :
    (A+B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact rk_add _ _

end Selector
end RankLinear
