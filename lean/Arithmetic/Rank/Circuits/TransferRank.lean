import Arithmetic.Rank.Circuits.TransferBasic

/-! Rank arithmetic on finite-dimensional linear maps over an arbitrary field. -/

namespace RankGap.Transfer

open Module

variable {K X Y Z : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]

noncomputable def rk (f : X →ₗ[K] Y) := finrank K (LinearMap.range f)

def Near (f g : X →ₗ[K] Y) (d : ℕ) : Prop := rk (f-g) ≤ d

@[simp] theorem rk_zero : rk (0 : X →ₗ[K] Y) = 0 := by rw [rk, LinearMap.range_zero, finrank_bot]
@[simp] theorem rk_neg (f : X →ₗ[K] Y) : rk (-f) = rk f := by rw [rk, rk, LinearMap.range_neg]
@[simp] theorem rk_id : rk (LinearMap.id : X →ₗ[K] X) = finrank K X := by rw [rk, LinearMap.range_id, finrank_top]
@[simp] theorem rk_one : rk (1 : End K X) = finrank K X := rk_id

theorem rk_inj {f : X →ₗ[K] Y} (h : Function.Injective f) : rk f = finrank K X :=
  LinearMap.finrank_range_of_inj h

theorem rk_onto {f : X →ₗ[K] Y} (h : Function.Surjective f) : rk f = finrank K Y := by
  rw [rk, LinearMap.range_eq_top.mpr h, finrank_top]

theorem rk_domain [FiniteDimensional K X] (f : X →ₗ[K] Y) : rk f ≤ finrank K X :=
  f.finrank_range_le

theorem rk_codomain [FiniteDimensional K Y] (f : X →ₗ[K] Y) : rk f ≤ finrank K Y :=
  (LinearMap.range f).finrank_le

theorem rk_null [FiniteDimensional K X] (f : X →ₗ[K] Y) :
    rk f + finrank K (LinearMap.ker f) = finrank K X := f.finrank_range_add_finrank_ker

theorem rk_add [FiniteDimensional K Y] (f g : X →ₗ[K] Y) :
    rk (f+g) ≤ rk f + rk g :=
  (Submodule.finrank_mono (LinearMap.range_add_le f g)).trans
    ((Nat.le_add_right _ _).trans_eq
      (Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) (LinearMap.range g)))

theorem rk_sub [FiniteDimensional K Y] (f g : X →ₗ[K] Y) :
    rk (f-g) ≤ rk f + rk g := by
  simpa only [sub_eq_add_neg,rk_neg] using rk_add f (-g)

theorem rk_sum [FiniteDimensional K Y] {α : Type*} (s : Finset α) (f : α → X →ₗ[K] Y) :
    rk (∑ i ∈ s, f i) ≤ ∑ i ∈ s, rk (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (rk_add _ _).trans (Nat.add_le_add_left ih _)

theorem rk_comp_left [FiniteDimensional K Z] (g : Y →ₗ[K] Z) (f : X →ₗ[K] Y) :
    rk (g ∘ₗ f) ≤ rk g :=
  Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

theorem rk_comp_right [FiniteDimensional K Y] (g : Y →ₗ[K] Z) (f : X →ₗ[K] Y) :
    rk (g ∘ₗ f) ≤ rk f := by
  unfold rk
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

theorem rk_mul_left [FiniteDimensional K X] (g f : End K X) :
    rk (g*f) ≤ rk g := rk_comp_left g f

theorem rk_mul_right [FiniteDimensional K X] (g f : End K X) :
    rk (g*f) ≤ rk f := rk_comp_right g f

theorem rk_comp_sub [FiniteDimensional K Y] [FiniteDimensional K Z]
    (f g : Y →ₗ[K] Z) (p q : X →ₗ[K] Y) :
    rk (f ∘ₗ p - g ∘ₗ q) ≤ rk (f-g) + rk (p-q) := by
  rw [show f ∘ₗ p - g ∘ₗ q = (f-g) ∘ₗ p + g ∘ₗ (p-q) by
    rw [LinearMap.sub_comp, LinearMap.comp_sub]; abel]
  exact (rk_add _ _).trans (Nat.add_le_add (rk_comp_left _ _) (rk_comp_right _ _))

theorem rk_mul_sub [FiniteDimensional K X] (f g p q : End K X) :
    rk (f*p - g*q) ≤ rk (f-g) + rk (p-q) := rk_comp_sub f g p q

theorem rk_triangle [FiniteDimensional K Y] (f g h : X →ₗ[K] Y) :
    rk (f-h) ≤ rk (f-g) + rk (g-h) := by
  simpa only [sub_add_sub_cancel] using rk_add (f-g) (g-h)

theorem rk_symm (f g : X →ₗ[K] Y) : rk (f-g) = rk (g-f) := by
  rw [← rk_neg (f-g), neg_sub]

theorem rk_le [FiniteDimensional K Y] (f g : X →ₗ[K] Y) :
    rk f ≤ rk g + rk (f-g) := by
  simpa only [add_sub_cancel] using rk_add g (f-g)

namespace Near

variable {f g h : X →ₗ[K] Y} {m n : ℕ}

theorem bound (a : Near f g m) : rk (f-g) ≤ m := a
theorem refl (f : X →ₗ[K] Y) : Near f f 0 := by simp [Near]
theorem symm (a : Near f g m) : Near g f m := by rw [Near,rk_symm]; exact a
theorem mono (a : Near f g m) (h : m ≤ n) : Near f g n := a.bound.trans h

theorem trans [FiniteDimensional K Y] (a : Near f g m) (b : Near g h n) :
    Near f h (m+n) := (rk_triangle f g h).trans (Nat.add_le_add a b)

theorem add [FiniteDimensional K Y] {p q : X →ₗ[K] Y} (a : Near f g m) (b : Near p q n) :
    Near (f+p) (g+q) (m+n) := by
  unfold Near
  rw [show f+p-(g+q) = (f-g)+(p-q) by abel]
  exact (rk_add _ _).trans (Nat.add_le_add a b)

theorem sub [FiniteDimensional K Y] {p q : X →ₗ[K] Y} (a : Near f g m) (b : Near p q n) :
    Near (f-p) (g-q) (m+n) := by
  unfold Near
  rw [show f-p-(g-q) = (f-g)-(p-q) by abel]
  exact (rk_sub _ _).trans (Nat.add_le_add a b)

theorem neg (a : Near f g m) : Near (-f) (-g) m := by
  rw [Near, show -f - -g = -(f-g) by abel, rk_neg]
  exact a

theorem comp [FiniteDimensional K Y] [FiniteDimensional K Z] {p q : Y →ₗ[K] Z}
    (a : Near p q m) (b : Near f g n) : Near (p ∘ₗ f) (q ∘ₗ g) (m+n) :=
  (rk_comp_sub _ _ _ _).trans (Nat.add_le_add a b)

theorem mul [FiniteDimensional K X] {f g p q : End K X}
    (a : Near f g m) (b : Near p q n) : Near (f*p) (g*q) (m+n) :=
  (rk_mul_sub _ _ _ _).trans (Nat.add_le_add a b)

theorem pre [FiniteDimensional K Y] (a : Near f g m) (p : Z →ₗ[K] X) :
    Near (f ∘ₗ p) (g ∘ₗ p) m := by
  rw [Near, ← LinearMap.sub_comp]
  exact (rk_comp_left _ _).trans a

theorem post [FiniteDimensional K Y] (a : Near f g m) (p : Y →ₗ[K] Z) :
    Near (p ∘ₗ f) (p ∘ₗ g) m := by
  rw [Near, ← LinearMap.comp_sub]
  exact (rk_comp_right _ _).trans a

theorem left [FiniteDimensional K X] {f g : End K X} (a : Near f g m) (p : End K X) :
    Near (p*f) (p*g) m := a.post p

theorem right [FiniteDimensional K X] {f g : End K X} (a : Near f g m) (p : End K X) :
    Near (f*p) (g*p) m := a.pre p

theorem rank [FiniteDimensional K Y] (a : Near f g m) : rk f ≤ rk g + m :=
  (rk_le _ _).trans (Nat.add_le_add_left a _)

theorem cancel {p : X →ₗ[K] Y} (a : Near (f+p) (g+p) m) : Near f g m := by
  simpa only [Near,add_sub_add_right_eq_sub] using a

end Near
end RankGap.Transfer
