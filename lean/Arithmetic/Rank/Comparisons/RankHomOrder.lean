import Arithmetic.Rank.Comparisons.RankHomPencil

/-!
Pencil rank domination is equivalent to Hom order over every field.
Only finite-dimensional vector spaces and linear algebra are involved.
-/
namespace RankHom
open Module LinearMap
noncomputable section
variable {K : Type*} [Field K] {ι U V W Y Z : Type} [Fintype ι]
  [Fintype U] [Fintype V] [Fintype W] [Fintype Y] [Fintype Z]

variable (A B : ι → Matrix V U K) (X : ι → Matrix Y W K)

def change (q : ker (forget A X)) : ker (forget B X) :=
  ⟨⟨q.val.val,by
      intro i
      have he := q.val.property i
      have hz : q.val.val.2 = 0 := q.property
      rw [hz,Matrix.zero_mul] at he ⊢
      exact he⟩,q.property⟩

def fixed : ker (forget A X) ≃ₗ[K] ker (forget B X) where
  toFun := change A B X
  invFun := change B A X
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem defect {T : ι → Matrix Y Z K} (h : Aligned X T) :
    finrank K (Hom A X) + (pencil A T).rank =
      finrank K (Hom B X) + (pencil B T).rank := by
  have h₁ := (forget A X).finrank_range_add_finrank_ker
  have h₂ := (forget B X).finrank_range_add_finrank_ker
  have h₃ := (obstruction A T).finrank_range_add_finrank_ker
  have h₄ := (obstruction B T).finrank_range_add_finrank_ker
  rw [exactness A h,(fixed A B X).finrank_eq] at h₁
  rw [exactness B h] at h₂
  rw [obstruction_rank] at h₃ h₄
  omega

def Pencils (A B : ι → Matrix V U K) : Prop :=
  ∀ (Y Z : Type) [Fintype Y] [Fintype Z] (T : ι → Matrix Y Z K),
    (pencil B T).rank ≤ (pencil A T).rank

theorem order_iff : Order A B ↔ Pencils A B := by
  constructor
  · intro h Y Z _ _ T
    let e := Fintype.equivFin Y
    let S (i : ι) := Matrix.reindex e (Equiv.refl Z) (T i)
    obtain ⟨r,X,hx⟩ := align_backward S
    have hd := defect A B X hx
    have hh := h _ _ X
    have he (D : ι → Matrix V U K) : (pencil D S).rank = (pencil D T).rank :=
      Matrix.rank_reindex ((Equiv.refl V).prodCongr e) (Equiv.refl _) (pencil D T)
    rw [he,he] at hd
    omega
  · intro h r s X
    obtain ⟨T,ht⟩ := align_forward X
    have hd := defect A B X ht
    have hh := h _ _ T
    omega

end
end RankHom
