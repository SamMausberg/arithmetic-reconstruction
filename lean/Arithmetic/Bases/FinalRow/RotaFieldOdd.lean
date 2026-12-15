import Arithmetic.Bases.FinalRow.RotaFieldFrame

/-!
# Reducing diagonal and off-diagonal vanishing to a coordinate basis

These two conditions will be obtained from alternating determinants in
all characteristics except two.
-/
open Matrix Finset
open scoped Classical

noncomputable section
namespace Rota.Field5

variable {K : Type*} [Field K]

def Uniform (w : Vec K) : Prop := ∀ i j, w i = w j

def Reduced (X Y : Frame K) : Prop :=
  (X.Coordinate ∧ Y.Dense) ∨ (Y.Coordinate ∧ X.Dense)

theorem uniform_or_uniform {v w : Vec K}
    (h : ∀ i j, (v i - v j) * (w i - w j) = 0) :
    Uniform v ∨ Uniform w := by
  by_cases he : Uniform v
  · exact Or.inl he
  right
  unfold Uniform at he
  push Not at he
  obtain ⟨i, j, hij⟩ := he
  have step (a b : Idx) (hab : v a ≠ v b) : w a = w b :=
    sub_eq_zero.mp ((mul_eq_zero.mp (h a b)).resolve_left (sub_ne_zero.mpr hab))
  have hw (k : Idx) : w i = w k := by
    by_cases hk : v i = v k
    · exact (step i j hij).trans (step j k (by rw [← hk]; exact hij.symm))
    exact step i k hk
  exact fun a b ↦ (hw a).symm.trans (hw b)

namespace Frame

variable {X Y : Frame K}

theorem full_of_uniform {a : Idx} (h : Uniform (X.profile a)) :
    Solid (X.x a) ∧ Solid (X.u a) := by
  have hn (i : Idx) : X.profile a i ≠ 0 := by
    intro hi
    have hu : ∀ j, X.profile a j = 0 := fun j ↦ (h j i).trans hi
    have ht := X.trace a
    simp [hu] at ht
  exact ⟨fun i ↦ left_ne_zero_of_mul (hn i), fun i ↦ right_ne_zero_of_mul (hn i)⟩

theorem coord_of_mixed (hu : ∀ a, Uniform (X.profile a))
    (hoff : ∀ a b i j, i ≠ j → X.proj a i j * Y.proj b j i = 0) :
    Y.Coordinate ∧ X.Dense := by
  obtain ⟨hx, hu'⟩ := full_of_uniform (hu 0)
  refine ⟨Y.coordinate_of_axes ?_, fun a ↦ (full_of_uniform (hu a)).1⟩
  intro b
  obtain ⟨i, hi⟩ := Y.flip.exists_ne_zero b
  change Y.u b i ≠ 0 at hi
  have hz (j : Idx) (hj : j ≠ i) : Y.x b j = 0 := by
    have he := hoff 0 b i j hj.symm
    change X.x 0 i * X.u 0 j * (Y.x b j * Y.u b i) = 0 at he
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
      (mul_ne_zero (hx i) (hu' j)))).resolve_right hi
  refine ⟨i, ?_, hz⟩
  obtain ⟨j, hj⟩ := Y.exists_ne_zero b
  have he : j = i := by
    by_contra hn
    exact hj (hz j hn)
  exact he ▸ hj

theorem reduce_mixed
    (hd : ∀ a b i j, (X.profile a i - X.profile a j) *
      (Y.profile b i - Y.profile b j) = 0)
    (hoff : ∀ a b i j, i ≠ j → X.proj a i j * Y.proj b j i = 0) :
    Reduced X Y := by
  by_cases hu : ∀ a, Uniform (X.profile a)
  · exact Or.inr (coord_of_mixed hu hoff)
  push Not at hu
  obtain ⟨a, ha⟩ := hu
  have hy (b : Idx) : Uniform (Y.profile b) :=
    (uniform_or_uniform (hd a b)).resolve_left ha
  exact Or.inl (coord_of_mixed hy fun b a i j hij ↦
    (mul_comm _ _).trans (hoff a b j i hij.symm))

end Frame
end Rota.Field5
