import Arithmetic.Rank.Operators.RankLinearProfile
import Arithmetic.Rank.Decidability.RankStrictKronecker

/-!
Amplified rank ratios of linear maps between full matrix spaces over a field.
-/
namespace RankRatio
open RankLinear
noncomputable section

abbrev Mat (K I : Type*) := Matrix I I K
abbrev Op (K I J : Type*) [Field K] := Mat K I →ₗ[K] Mat K J

variable {K I J β γ : Type*} [Field K]

def slice (X : Mat K (I × β)) (u v : β) : Mat K I :=
  X.submatrix (fun i => (i,u)) (fun i => (i,v))

def amp (β : Type*) (F : Op K I J) : Op K (I × β) (J × β) where
  toFun X := Matrix.of fun p q => F (slice X p.2 q.2) p.1 q.1
  map_add' X Y := by
    ext i j
    have he (u v : β) : slice (X+Y) u v = slice X u v + slice Y u v := rfl
    simp [he]
  map_smul' a X := by
    ext i j
    have he (u v : β) : slice (a • X) u v = a • slice X u v := rfl
    simp [he]

theorem amp_apply (F : Op K I J) (X : Mat K (I × β)) (p q : J × β) :
    amp β F X p q = F (slice X p.2 q.2) p.1 q.1 := rfl

def select (K : Type*) [Field K] (F : Selector I J) : Op K I J where
  toFun X := Matrix.of fun i j => (F.pick i j).elim 0 fun p => X p.1 p.2
  map_add' X Y := by
    ext i j
    cases h : F.pick i j <;> simp [h]
  map_smul' a X := by
    ext i j
    cases h : F.pick i j <;> simp [h]

theorem reindex (e : β ≃ γ) (F : Op K I J) (X : Mat K (I × β)) :
    let P := (Equiv.refl I).prodCongr e
    let Q := (Equiv.refl J).prodCongr e
    amp _ F (Matrix.reindex P P X) = Matrix.reindex Q Q (amp β F X) := rfl

variable [Fintype I] [Fintype J] [Fintype β]

def raw (F : Op K I J) (N : ℕ) : Set ℝ :=
  {x | ∃ X : Mat K (I × Fin N), 0 < X.rank ∧ x = ((amp (Fin N) F X).rank:ℝ)/X.rank}

theorem select_raw (F : Selector I J) : raw (select K F) = level K F := rfl

def pairSet (F : Op K I J) (a b : ℕ) :=
  ∃ N, ∃ X : Mat K (I × Fin N), X.rank = a ∧ (amp (Fin N) F X).rank = b

theorem pair (F : Op K I J) (X : Mat K (I × β)) :
    pairSet F X.rank (amp β F X).rank := by
  let e := Fintype.equivFin β
  let P := (Equiv.refl I).prodCongr e
  refine ⟨_,Matrix.reindex P P X,Matrix.rank_reindex _ _ _,?_⟩
  rw [reindex,Matrix.rank_reindex]

theorem raw_level (F : Op K I J) (X : Mat K (I × β)) (h : 0 < X.rank) :
    ((amp β F X).rank:ℝ) / X.rank ∈ raw F (Fintype.card β) := by
  let e := Fintype.equivFin β
  let P := (Equiv.refl I).prodCongr e
  refine ⟨Matrix.reindex P P X,by rwa [Matrix.rank_reindex],?_⟩
  rw [reindex,Matrix.rank_reindex,Matrix.rank_reindex]

abbrev values (F : Op K I J) := allLevels (raw F)
abbrev lower (F : Op K I J) := delta (raw F)

theorem value (F : Op K I J) (X : Mat K (I × β)) (h : 0 < X.rank) :
    ((amp β F X).rank:ℝ) / X.rank ∈ values F := by
  have hh := h.trans_le X.rank_le_card_width
  rw [Fintype.card_prod] at hh
  exact ⟨_,Nat.pos_of_ne_zero (fun he => by rw [he,mul_zero] at hh; omega),raw_level F X h⟩

theorem nonnegative (F : Op K I J) : (0:ℝ) ∈ lowerBounds (values F) := by
  rintro _ ⟨_,_,_,_,rfl⟩
  positivity

theorem nonempty [Nonempty I] (F : Op K I J) : (values F).Nonempty := by
  classical
  exact ⟨_,value F (1 : Mat K (I × Unit)) (by rw [Matrix.rank_one]; exact Fintype.card_pos)⟩

theorem glb [Nonempty I] (F : Op K I J) : IsGLB (values F) (lower F) :=
  isGLB_csInf (nonempty F) ⟨_,nonnegative F⟩

theorem rank_sum [Fintype γ] (F : γ → Mat K I) :
    (∑ i, F i).rank ≤ ∑ i, (F i).rank := by
  classical
  suffices ∀ s : Finset γ, (∑ i ∈ s, F i).rank ≤ ∑ i ∈ s, (F i).rank from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (Selector.rank_add _ _).trans (Nat.add_le_add_left ih _)

end
end RankRatio
