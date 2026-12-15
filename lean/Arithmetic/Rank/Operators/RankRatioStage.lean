import Arithmetic.Rank.Operators.RankRatioInterval

/-!
For the tensor product, rearranging the indices factors every amplified
evaluation into two ordinary amplified evaluations.
-/
namespace RankRatio
open RankLinear
noncomputable section
variable {K I J L M β : Type*} [Field K]

def fibre (X : Mat K (I × L)) (i j : I) : Mat K L :=
  X.submatrix (Prod.mk i) (Prod.mk j)

def second (I : Type*) (G : Op K L M) : Op K (I × L) (I × M) where
  toFun X := Matrix.of fun p q => G (fibre X p.1 q.1) p.2 q.2
  map_add' X Y := by
    ext i j
    have he (u v : I) : fibre (X+Y) u v = fibre X u v + fibre Y u v := rfl
    simp [he]
  map_smul' a X := by
    ext i j
    have he (u v : I) : fibre (a • X) u v = a • fibre X u v := rfl
    simp [he]

def product (F : Op K I J) (G : Op K L M) : Op K (I × L) (J × M) :=
  (amp M F).comp (second I G)

def rotate (I L β : Type*) : ((I × L) × β) ≃ L × (I × β) :=
  (Equiv.prodCongr (Equiv.prodComm I L) (Equiv.refl β)).trans (Equiv.prodAssoc L I β)

def start (X : Mat K ((I × L) × β)) : Mat K (L × (I × β)) :=
  Matrix.reindex (rotate I L β) (rotate I L β) X

def middle (G : Op K L M) (X : Mat K ((I × L) × β)) : Mat K (I × (M × β)) :=
  let e := (rotate I M β).symm.trans (Equiv.prodAssoc I M β)
  Matrix.reindex e e (amp (I × β) G (start X))

variable [Fintype I] [Fintype J] [Fintype L] [Fintype M] [Fintype β]

theorem start_rank (X : Mat K ((I × L) × β)) : (start X).rank = X.rank :=
  Matrix.rank_reindex _ _ _

omit [Fintype L] in
theorem middle_rank (G : Op K L M) (X : Mat K ((I × L) × β)) :
    (middle G X).rank = (amp (I × β) G (start X)).rank :=
  Matrix.rank_reindex _ _ _

omit [Fintype I] [Fintype L] in
theorem finish_rank (F : Op K I J) (G : Op K L M) (X : Mat K ((I × L) × β)) :
    (amp (M × β) F (middle G X)).rank = (amp β (product F G) X).rank :=
  Matrix.rank_reindex (Equiv.prodAssoc J M β) (Equiv.prodAssoc J M β)
    (amp β (product F G) X)

theorem through_zero {X : Mat K (I × β)} (h : X.rank = 0) (F : Op K I J) :
    (amp β F X).rank = 0 := by
  have hx : X = 0 := Classical.byContradiction (fun he =>
    ((rank_positive he).ne' h))
  rw [hx,map_zero,Matrix.rank_zero]

theorem factor [Nonempty I] (F : Op K I J) (G : Op K L M) {z : ℝ}
    (h : z ∈ values (product F G)) :
    ∃ x ∈ values F, ∃ y ∈ values G, z = x*y := by
  obtain ⟨N,_,X,hx,rfl⟩ := h
  have hs := value G (start X) (by rwa [start_rank])
  rw [start_rank,← middle_rank] at hs
  rw [← finish_rank]
  rcases Nat.eq_zero_or_pos (middle G X).rank with hz|hp
  · obtain ⟨x,h⟩ := nonempty F
    exact ⟨x,h,_,hs,by rw [through_zero hz,hz,Nat.cast_zero,zero_div,mul_zero]⟩
  · refine ⟨_,value F _ hp,_,hs,?_⟩
    rw [div_mul_div_cancel₀ (by positivity)]

end
end RankRatio
