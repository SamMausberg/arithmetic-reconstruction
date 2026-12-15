import Arithmetic.Rank.Operators.RankRatioBasic

/-!
On the upper side the exact amplified rank ratio is finite-level data:
the rank of the Choi matrix. No positivity assumption is needed.
-/
namespace RankRatio
open RankLinear RankUniversal.Postfix
open scoped Matrix
noncomputable section
open Classical
variable {K I J β : Type*} [Field K]

def spike (i u : I) : K := if i = u then 1 else 0

def seed (K I : Type*) [Field K] : Mat K (I × I) :=
  Matrix.of fun p q => spike p.1 p.2 * spike q.1 q.2

def choi (F : Op K I J) : Mat K (J × I) := amp I F (seed K I)

def tensor (a b : I × β → K) : Mat K (I × β) := Matrix.of fun p q => a p * b q

variable [Fintype I] [Fintype J] [Fintype β]

theorem seed_rank [Nonempty I] : (seed K I).rank = 1 := by
  let A : Matrix (I × I) (Fin 1) K := Matrix.of fun p _ => spike p.1 p.2
  let B : Matrix (Fin 1) (I × I) K := Matrix.of fun _ p => spike p.1 p.2
  have h : seed K I = A*B := by ext i j; simp [A,B,Matrix.mul_apply,seed]
  let i : I := Classical.arbitrary I
  let f : Unit → I × I := fun _ => (i,i)
  have e : (seed K I).submatrix f f = 1 := by ext u v; simp [seed,f,spike]
  have l := sampled_le (seed K I) f f
  rw [e,Matrix.rank_one,Fintype.card_unit] at l
  exact le_antisymm (NCPoly.rank_of_factor h) l

theorem tensor_rank (F : Op K I J) (a b : I × β → K) :
    (amp β F (tensor a b)).rank ≤ (choi F).rank := by
  let A : Matrix (J × β) (J × I) K := Matrix.of fun p q =>
    if q.1 = p.1 then a (q.2,p.2) else 0
  let B : Matrix (J × I) (J × β) K := Matrix.of fun p q =>
    if p.1 = q.1 then b (p.2,q.2) else 0
  have h (u v : β) : slice (tensor a b) u v =
      ∑ i : I, ∑ j : I, (a (i,u) * b (j,v)) • slice (seed K I) i j := by
    ext r s
    simp [tensor,slice,seed,spike,Matrix.sum_apply,mul_ite]
  have hA (i j : J) (u : β) (s : I) : (A*choi F) (i,u) (j,s) =
      ∑ r : I, a (r,u) * F (slice (seed K I) r s) i j := by
    simp [A,choi,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,amp_apply]
  have he : amp β F (tensor a b) = A * choi F * B := by
    ext ⟨i,u⟩ ⟨j,v⟩
    simp [amp_apply,h,map_sum,Matrix.sum_apply,B,Matrix.mul_apply (M := A*choi F),
      Fintype.sum_prod_type,hA,mul_ite,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem choi_upper (F : Op K I J) (X : Mat K (I × β)) :
    (amp β F X).rank ≤ (choi F).rank * X.rank := by
  obtain ⟨A,B,h⟩ := NCPoly.rank_factors X
  let R (i : Fin X.rank) := tensor (fun p => A p i) (fun q => B i q)
  have he : X = ∑ i, R i := by
    apply h.trans
    ext i j
    simp [R,tensor,Matrix.sum_apply,Matrix.mul_apply]
  calc
    _ = (amp β F (∑ i, R i)).rank := congrArg (fun Y => (amp β F Y).rank) he
    _ ≤ ∑ _ : Fin X.rank, (choi F).rank := by
      rw [map_sum]
      exact (rank_sum _).trans (Finset.sum_le_sum (fun _ _ => tensor_rank _ _ _))
    _ = _ := by simp [mul_comm]

end
end RankRatio
