import Arithmetic.Rank.Operators.RankRatioStage

/-! Every product of finite rank ratios occurs on a Kronecker input. -/
namespace RankRatio
open RankUniversal.Graphs.Strict
open scoped Kronecker
noncomputable section
variable {K I J L M β γ : Type*} [Field K]

theorem kron_rank [Fintype I] [Fintype J] (A : Mat K I) (B : Mat K J) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  obtain ⟨P,Q,h⟩ := compression A le_rfl
  obtain ⟨U,V,g⟩ := compression B le_rfl
  have he : (P ⊗ₖ U) * (A ⊗ₖ B) * (Q ⊗ₖ V) = 1 := by
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,h,g,Matrix.one_kronecker_one]
  have hh := (Matrix.rank_mul_le_left ((P ⊗ₖ U)*(A ⊗ₖ B)) (Q ⊗ₖ V)).trans
    (Matrix.rank_mul_le_right _ _)
  rw [he,Matrix.rank_one,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hh
  exact le_antisymm (rank_kron _ _) hh

def combine (A : Mat K (I × β)) (B : Mat K (L × γ)) :
    Mat K ((I × L) × (β × γ)) :=
  let e := Equiv.prodProdProdComm I β L γ
  Matrix.reindex e e (A ⊗ₖ B)

theorem combine_apply (A : Mat K (I × β)) (B : Mat K (L × γ))
    (i j : I) (l m : L) (u v : β) (s t : γ) :
    combine A B ((i,l),(u,s)) ((j,m),(v,t)) = A (i,u) (j,v) * B (l,s) (m,t) := rfl

theorem combine_amp (F : Op K I J) (G : Op K L M) (A : Mat K (I × β)) (B : Mat K (L × γ)) :
    amp (β × γ) (product F G) (combine A B) = combine (amp β F A) (amp γ G B) := by
  ext ⟨⟨i,l⟩,u,s⟩ ⟨⟨j,m⟩,v,t⟩
  let X := slice (combine A B) (u,s) (v,t)
  have hb (r c : I) : fibre X r c = A (r,u) (c,v) • slice B s t := rfl
  have ha : slice (second I G X) l m = G (slice B s t) l m • slice A u v := by
    ext r c
    change G (fibre X r c) l m = G (slice B s t) l m * A (r,u) (c,v)
    rw [hb,map_smul,Matrix.smul_apply,smul_eq_mul,mul_comm]
  change F (slice (second I G X) l m) i j = F (slice A u v) i j * G (slice B s t) l m
  rw [ha,map_smul,Matrix.smul_apply,smul_eq_mul,mul_comm]

variable [Fintype I] [Fintype J] [Fintype L] [Fintype M] [Fintype β] [Fintype γ]

theorem combine_rank (A : Mat K (I × β)) (B : Mat K (L × γ)) :
    (combine A B).rank = A.rank * B.rank := by
  rw [combine,Matrix.rank_reindex,kron_rank]

theorem times {F : Op K I J} {G : Op K L M} {x y : ℝ}
    (hx : x ∈ values F) (hy : y ∈ values G) : x*y ∈ values (product F G) := by
  obtain ⟨_,_,A,hA,rfl⟩ := hx
  obtain ⟨_,_,B,hB,rfl⟩ := hy
  have h := value (product F G) (combine A B) (by rw [combine_rank]; exact Nat.mul_pos hA hB)
  rw [combine_amp,combine_rank,combine_rank,Nat.cast_mul,Nat.cast_mul,← div_mul_div_comm] at h
  exact h

end
end RankRatio
