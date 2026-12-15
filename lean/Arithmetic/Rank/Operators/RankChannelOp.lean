import Arithmetic.Rank.Operators.RankLinearProfile
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic

/-!
Completely positive linear maps on finite complex matrix algebras.
Amplification is defined by applying the same linear map to every slice.
-/
namespace RankChannel
open RankLinear
open scoped Matrix ComplexOrder
noncomputable section
abbrev Mat (I : Type*) := Matrix I I ℂ
abbrev Op (I J : Type*) := Mat I →ₗ[ℂ] Mat J
variable {I J L β γ : Type*}

def slice (X : Mat (I × β)) (u v : β) : Mat I :=
  X.submatrix (fun i => (i,u)) (fun i => (i,v))

def amp (β : Type*) (F : Op I J) : Op (I × β) (J × β) where
  toFun X := Matrix.of fun p q => F (slice X p.2 q.2) p.1 q.1
  map_add' X Y := by
    ext i j
    have he (u v : β) : slice (X+Y) u v = slice X u v + slice Y u v := rfl
    simp [he]
  map_smul' a X := by
    ext i j
    have he (u v : β) : slice (a • X) u v = a • slice X u v := rfl
    simp [he]

theorem amp_apply (F : Op I J) (X : Mat (I × β)) (p q : J × β) :
    amp β F X p q = F (slice X p.2 q.2) p.1 q.1 := rfl

theorem amp_smul (F : Op I J) (a : ℂ) (X : Mat (I × β)) :
    amp β (a • F) X = a • amp β F X := rfl

theorem amp_sum [Fintype γ] (F : γ → Op I J) (X : Mat (I × β)) :
    amp β (∑ i, F i) X = ∑ i, amp β (F i) X := by
  ext p q
  simp only [amp_apply,LinearMap.sum_apply,Matrix.sum_apply]

theorem amp_comp (G : Op J L) (F : Op I J) (X : Mat (I × β)) :
    amp β (G.comp F) X = amp β G (amp β F X) := rfl

def CP [Fintype I] [Fintype J] (F : Op I J) : Prop :=
  ∀ (β : Type) [Fintype β] (X : Mat (I × β)), X.PosSemidef → (amp β F X).PosSemidef

def Channel [Fintype I] [Fintype J] (F : Op I J) : Prop :=
  CP F ∧ ∀ X : Mat I, (F X).trace = X.trace

variable [Fintype I] [Fintype J] [Fintype L]

theorem CP.comp {G : Op J L} {F : Op I J} (hg : CP G) (hf : CP F) :
    CP (G.comp F) := fun β _ X h => hg β _ (hf β X h)

theorem CP.add {F G : Op I J} (hf : CP F) (hg : CP G) : CP (F+G) :=
  fun β _ X h => (hf β X h).add (hg β X h)

theorem CP.smul {F : Op I J} (hf : CP F) {a : ℂ} (h : 0 ≤ a) : CP (a • F) :=
  fun β _ X hx => (hf β X hx).smul h

theorem cp_sum [Fintype γ] {F : γ → Op I J} (h : ∀ i, CP (F i)) :
    CP (∑ i, F i) := by
  classical
  suffices ∀ s : Finset γ, CP (∑ i ∈ s, F i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact fun _ _ _ _ => Matrix.PosSemidef.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

theorem rank_scale [Fintype β] {a : ℂ} (ha : a ≠ 0) (X : Mat β) :
    (a • X).rank = X.rank := by
  classical
  have aux (u : ℂ) (Y : Mat β) : (u • Y).rank ≤ Y.rank := by
    rw [show u • Y = (u • (1 : Mat β)) * Y by rw [Matrix.smul_mul,Matrix.one_mul]]
    exact Matrix.rank_mul_le_right _ _
  exact le_antisymm (aux a X) (by simpa [inv_smul_smul₀ ha] using aux a⁻¹ (a • X))

theorem rank_sum [Fintype γ] (F : γ → Mat I) :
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
end RankChannel
