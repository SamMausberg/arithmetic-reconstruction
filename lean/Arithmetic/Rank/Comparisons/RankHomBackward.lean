import Arithmetic.Rank.Comparisons.RankHomCompressed
import Arithmetic.Rank.Comparisons.RankHomDiagonal

/-! The three-arrow embedding preserves and reflects Hom order. -/
namespace RankHom.Three
open Module LinearMap
noncomputable section
open Classical
variable {K : Type*} [Field K] {U Y P : Type} {m : ℕ}
  [Fintype P] (S : Ports m → Matrix Y P K)

def extend (i : Ports m) : Matrix (Codomain m P Y) P K :=
  Matrix.of fun a p => a.elim (fun _ => 0) (fun y => S i y p)

theorem read (i : Ports m) : induced (chainEquiv S) i = extend S i := by
  apply Matrix.ext_of_mulVec_single
  intro p
  change (induced (chainEquiv S) i).mulVecLin _ = _
  rw [induced_apply]
  have ht : triple S 2 = last S := by simp [triple]
  rw [ht]
  funext a
  change (last S).mulVec (along (Pi.single p 1) i) a =
    (extend S i).mulVec (Pi.single p 1) a
  cases a <;> simp [Matrix.mulVec,dotProduct,last,along,extend,Fintype.sum_prod_type,
    mul_ite,Pi.single_apply]

variable [Fintype U] (A B : Ports m → Matrix U U K)

theorem read_rank [Fintype Y] :
    (pencil A (induced (chainEquiv S))).rank = (pencil A S).rank := by
  let f : U × Codomain m P Y → Option (U × Y) :=
    fun a => a.2.elim (fun _ => none) (fun y => some (a.1,y))
  have h : pencil A (induced (chainEquiv S)) =
      RankLinear.cut (pencil A S) f some := by
    ext ⟨u,a⟩ ⟨v,p⟩
    cases a <;> simp [pencil,read,extend,f,RankLinear.cut]
  rw [h]
  exact RankLinear.cut_exact _ _ _ (fun a => (a.1,.inr a.2)) (fun p => p) (fun _ => rfl) (fun _ => rfl)

theorem backward (h : Pencils (lift A) (lift B)) : Pencils A B := by
  intro Y P _ _ S
  have he := (compare (chainEquiv S) A B).mp (h _ _ (triple S))
  rwa [read_rank,read_rank] at he

theorem order : Order (lift A) (lift B) ↔ Order A B := by
  rw [order_iff,order_iff]
  exact ⟨backward _ _,forward _ _⟩

end
end RankHom.Three
