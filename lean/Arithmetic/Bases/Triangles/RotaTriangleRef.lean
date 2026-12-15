import Arithmetic.Bases.Triangles.RotaTrianglePositive
import Mathlib.Algebra.Group.Basic

/-! # Cyclic coordinates in a group table -/
noncomputable section
namespace Rota.Triangle
open Set
open scoped Classical
variable {G α τ : Type*}

@[simp] lemma inc_inc (i : Fin 3) : i+1+1 = i+2 := by decide +revert
@[simp] lemma inc_dec (i : Fin 3) : i+1+2 = i := by decide +revert
@[simp] lemma dec_inc (i : Fin 3) : i+2+1 = i := by decide +revert
@[simp] lemma dec_dec (i : Fin 3) : i+2+2 = i+1 := by decide +revert

lemma cases3 (i k : Fin 3) : k = i ∨ k = i+1 ∨ k = i+2 := by decide +revert

@[simp] lemma triple_fst (i : Fin 3) (x y z : G) : triple i x y z i = x := if_pos rfl
@[simp] lemma triple_snd (i : Fin 3) (x y z : G) : triple i x y z (i+1) = y := by
  have h : i+1 ≠ i := by decide +revert
  simp [triple,h]
@[simp] lemma triple_third (i : Fin 3) (x y z : G) : triple i x y z (i+2) = z := by
  have h : i+2 ≠ i := by decide +revert
  have h' : i+2 ≠ i+1 := by decide +revert
  simp only [triple,if_neg h,if_neg h']

lemma tri_ext (i : Fin 3) {p q : Tri G}
    (h : p i = q i) (h' : p (i+1) = q (i+1)) (h'' : p (i+2) = q (i+2)) : p = q := by
  funext k
  rcases cases3 i k with rfl|rfl|rfl <;> assumption

lemma rotate (i : Fin 3) (x y z : G) : triple (i+1) y z x = triple i x y z := by
  apply tri_ext (i+1)
  · rw [triple_fst,triple_snd]
  · rw [triple_snd,inc_inc,triple_third]
  rw [triple_third,inc_dec,triple_fst]

variable [Group G]

@[simp] lemma ref_fst (i : Fin 3) (x y : G) : ref i x y i = x := triple_fst .. 
@[simp] lemma ref_snd (i : Fin 3) (x y : G) : ref i x y (i+1) = y := triple_snd ..
@[simp] lemma ref_third (i : Fin 3) (x y : G) : ref i x y (i+2) = third x y := triple_third ..

@[simp] lemma third_left (x y : G) : third y (third x y) = x := by
  simp [third,← mul_assoc]

@[simp] lemma third_right (x y : G) : third (third x y) x = y := by
  simp [third,mul_assoc]

lemma latin_ref (i : Fin 3) (x y : G) : Latin (ref i x y) := by
  have h (i : Fin 3) (x y : G) : ref (i+1) y (third x y) = ref i x y := by
    unfold ref
    rw [third_left,rotate]
  have h₀ (a b : G) : Latin (ref 0 a b) := by
    change ref 0 a b 0 * ref 0 a b (0+1) * ref 0 a b (0+2) = 1
    rw [ref_fst,ref_snd,ref_third,third,mul_inv_cancel]
  rcases cases3 0 i with rfl|rfl|rfl
  · exact h₀ _ _
  · rw [← h,← h,inc_inc,inc_dec]
    exact h₀ _ _
  rw [← h,dec_inc]
  exact h₀ _ _

lemma latin_rotate (p : Tri G) (hp : Latin p) (i : Fin 3) :
    p i * p (i+1) * p (i+2) = 1 := by
  have step {a b c : G} (h : a*b*c=1) : b*c*a=1 := by
    rw [mul_assoc] at h
    rw [eq_inv_of_mul_eq_one_right h,inv_mul_cancel]
  rcases cases3 0 i with rfl|rfl|rfl
  · exact hp
  · exact step hp
  exact step (step hp)

lemma ref_eq (p : Tri G) (hp : Latin p) (i : Fin 3) : ref i (p i) (p (i+1)) = p := by
  apply tri_ext i
  · rw [ref_fst]
  · rw [ref_snd]
  rw [ref_third,third]
  exact (eq_inv_of_mul_eq_one_right (latin_rotate p hp i)).symm

end Rota.Triangle
