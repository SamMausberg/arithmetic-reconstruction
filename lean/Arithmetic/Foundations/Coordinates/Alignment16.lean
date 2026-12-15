import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Metric estimates for "The cost of a common basis" and
"What all the deletions forget". These statements work over any field.
-/

namespace Alignment16
open Module Finset
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def size (X : Submodule K V) : ℤ := finrank K X

def edit (X Y : Submodule K V) : ℤ :=
  size X + size Y - 2 * size (X ⊓ Y)

lemma mono {X Y : Submodule K V} (h : X ≤ Y) : size X ≤ size Y := by
  unfold size
  exact_mod_cast Submodule.finrank_mono h

lemma modular (X Y : Submodule K V) :
    size (X ⊔ Y) + size (X ⊓ Y) = size X + size Y := by
  unfold size
  exact_mod_cast X.finrank_sup_add_finrank_inf_eq Y

theorem triangle (X Y Z : Submodule K V) : edit X Z ≤ edit X Y + edit Y Z := by
  have h₁ := mono (show X ⊓ Y ⊔ Y ⊓ Z ≤ Y from sup_le inf_le_right inf_le_left)
  have h₂ := mono (show (X ⊓ Y) ⊓ (Y ⊓ Z) ≤ X ⊓ Z from
      inf_le_inf inf_le_left inf_le_right)
  unfold edit
  linarith [modular (X ⊓ Y) (Y ⊓ Z)]

lemma drop (X Y P : Submodule K V) :
    size (X ⊓ P) - size ((X ⊓ Y) ⊓ P) ≤ size X - size (X ⊓ Y) := by
  have h := modular (X ⊓ Y) (X ⊓ P)
  rw [inf_assoc, inf_left_comm Y, ← inf_assoc, inf_idem, ← inf_assoc] at h
  have b := mono (show (X ⊓ Y) ⊔ (X ⊓ P) ≤ X from sup_le inf_le_left inf_le_left)
  linarith

theorem nonexpanding (X Y P : Submodule K V) :
    edit (X ⊓ P) (Y ⊓ P) ≤ edit X Y := by
  have h := drop Y X P
  rw [inf_comm Y X] at h
  unfold edit
  rw [inf_inf_inf_comm, inf_idem]
  linarith [drop X Y P]

theorem pair (X Y A B : Submodule K V) :
    edit (X ⊓ Y) (A ⊓ B) ≤ edit X A + edit Y B := by
  have h := nonexpanding Y B A
  rw [inf_comm Y A, inf_comm B A] at h
  linarith [triangle (X ⊓ Y) (A ⊓ Y) (A ⊓ B), nonexpanding X A Y]

lemma projected {U : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (f : V →ₗ[K] U) (X : Submodule K V) :
    size (X.map f) + size (X ⊓ LinearMap.ker f) = size X := by
  have e := LinearMap.finrank_range_add_finrank_ker (f.domRestrict X)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq X, Submodule.map_comap_eq,
    Submodule.range_subtype] at e
  unfold size
  exact_mod_cast e

/-- The exact extra term after projecting away the distinguished axes. -/
theorem projection {U : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (f : V →ₗ[K] U) (X Y : Submodule K V) :
    edit X Y = edit (X.map f) (Y.map f) +
      edit (X ⊓ LinearMap.ker f) (Y ⊓ LinearMap.ker f) +
      2 * (size (X.map f ⊓ Y.map f) - size ((X ⊓ Y).map f)) := by
  unfold edit
  rw [inf_inf_inf_comm, inf_idem]
  linarith [projected f X, projected f Y, projected f (X ⊓ Y)]

/-- Moving a basis by g can increase a member's price by at most twice
the rank of g minus the identity. -/
theorem move (X : Submodule K V) (g : V ≃ₗ[K] V) :
    edit X (X.map g.toLinearMap) ≤
      2 * size (LinearMap.range (g.toLinearMap - LinearMap.id)) := by
  let f : V →ₗ[K] V := g.toLinearMap - LinearMap.id
  have hker : X ⊓ LinearMap.ker f ≤ X ⊓ X.map g.toLinearMap := by
    intro x hx
    have eq : g.toLinearMap x - x = 0 := hx.2
    exact ⟨hx.1, x, hx.1, sub_eq_zero.mp eq⟩
  have hmap : size (X.map g.toLinearMap) = size X := by
    unfold size
    rw [g.finrank_map_eq]
  have hr := mono (show X.map f ≤ LinearMap.range f from by
    rintro z ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩)
  unfold edit
  change _ ≤ 2 * size (LinearMap.range f)
  linarith [projected f X, mono hker]

/-- Use a fixed-point-free permutation of the copies, for example a cyclic shift.
Some adjacent pair of these copies gives a good anchor approximation. -/
theorem cheap_pair {ι : Type*} [Fintype ι] [Nonempty ι] (A : Submodule K V)
    (X Y : ι → Submodule K V) (σ : Equiv.Perm ι)
    (h : ∀ i, X i ⊓ X (σ i) = A) :
    ∃ i, (Fintype.card ι : ℤ) * edit A (Y i ⊓ Y (σ i)) ≤
              2 * ∑ j, edit (X j) (Y j) := by
  have hsum : ∑ i, edit A (Y i ⊓ Y (σ i)) ≤ 2 * ∑ j, edit (X j) (Y j) := by
    calc
      _ ≤ ∑ i, (edit (X i) (Y i) + edit (X (σ i)) (Y (σ i))) := by
        refine sum_le_sum (fun i _ => ?_)
        simpa only [h i] using pair (X i) (X (σ i)) (Y i) (Y (σ i))
      _ = _ := by
        rw [sum_add_distrib, Equiv.sum_comp σ (fun i => edit (X i) (Y i)), two_mul]
  obtain ⟨i, _, hi⟩ := exists_min_image (univ : Finset ι)
    (fun j => edit A (Y j ⊓ Y (σ j))) univ_nonempty
  refine ⟨i, le_trans ?_ hsum⟩
  simpa using (sum_le_sum hi)

/-- Numerical stability after aligning the approximated aggregate spaces. -/
theorem force_zero (N m s D rank loss B : ℤ)
    (hm : 0 ≤ m) (hs : 0 ≤ s)
    (copies : 8*m < N) (avg : N*D ≤ 2*s)
    (align : rank ≤ 2*D) (moveCost : B ≤ loss + 2*m*rank)
    (price : loss+s ≤ B) : s = 0 := by
  by_contra h
  have hn : 0 < N := by nlinarith
  have a := mul_le_mul_of_nonneg_left avg (show 0 ≤ 4*m by nlinarith)
  have b := mul_le_mul_of_nonneg_left align (show 0 ≤ 2*m*N by nlinarith)
  have c := mul_lt_mul_of_pos_right copies (show 0 < s by omega)
  have d := mul_le_mul_of_nonneg_left (show s ≤ 2*m*rank by linarith) hn.le
  linarith

/-- A single comparison of the two flags bounds the rank of any change
of identification. This applies to every rectangle entry in Swaps §1. -/
theorem intersection_bound {U : Type*} [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] (A B : V ≃ₗ[K] U)
    (X Y : Submodule K V) :
    size (X ⊓ Y) ≤ size (X.map A.toLinearMap ⊓ Y.map B.toLinearMap) +
      size (LinearMap.range (A.toLinearMap - B.toLinearMap)) := by
  let f : V →ₗ[K] U := A.toLinearMap - B.toLinearMap
  let Z := (X ⊓ Y) ⊓ LinearMap.ker f
  have incl : Z.map A.toLinearMap ≤ X.map A.toLinearMap ⊓ Y.map B.toLinearMap := by
    rintro _ ⟨z, hz, rfl⟩
    have eq : A.toLinearMap z - B.toLinearMap z = 0 := hz.2
    exact ⟨⟨z, hz.1.1, rfl⟩, z, hz.1.2, (sub_eq_zero.mp eq).symm⟩
  have eq : size (Z.map A.toLinearMap) = size Z := by
    unfold size
    rw [A.finrank_map_eq]
  have hr := mono (show (X ⊓ Y).map f ≤ LinearMap.range f from by
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩)
  have hi := mono incl
  rw [eq] at hi
  unfold Z at hi
  change _ ≤ _ + size (LinearMap.range f)
  linarith [projected f (X ⊓ Y)]

/-- Kernel and image cannot increase when taking the intersection. -/
theorem slot_loss {U : Type*} [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] (f : V →ₗ[K] U) (X Y : Submodule K V) :
    max (size (X.map f) - size (Y.map f)) 0 +
    max (size (X ⊓ LinearMap.ker f) - size (Y ⊓ LinearMap.ker f)) 0 ≤
      size X - size (X ⊓ Y) := by
  have h₁ := mono (Submodule.map_mono (f := f) (show X ⊓ Y ≤ X from inf_le_left))
  have h₂ := mono (Submodule.map_mono (f := f) (show X ⊓ Y ≤ Y from inf_le_right))
  have h₃ := mono (show (X ⊓ Y) ⊓ LinearMap.ker f ≤ X ⊓ LinearMap.ker f from
    inf_le_inf inf_le_left le_rfl)
  have h₄ := mono (show (X ⊓ Y) ⊓ LinearMap.ker f ≤ Y ⊓ LinearMap.ker f from
    inf_le_inf inf_le_right le_rfl)
  have a := projected f X
  have b := projected f (X ⊓ Y)
  simp only [max_def]
  split_ifs <;> linarith

end
end Alignment16
