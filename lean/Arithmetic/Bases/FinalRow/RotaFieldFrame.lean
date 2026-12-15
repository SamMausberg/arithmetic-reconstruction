import Arithmetic.Bases.FinalRow.RotaFieldDef

/-!
# Dual bases and coordinate restrictions

A frame is an indexed basis together with its dual. We use two elementary
dimension bounds on coordinate restrictions. In particular, if the columns
in J restrict to a common direction on I, then |I| + |J| ≤ 6.
-/
open Matrix Finset Module
open scoped Classical

noncomputable section
namespace Rota.Field5

variable {K : Type*} [Field K]

structure Frame (K : Type*) [Field K] where
  x : Idx → Vec K
  u : Idx → Vec K
  dual (a b : Idx) : u a ⬝ᵥ x b = if a = b then 1 else 0
  complete (i j : Idx) : (∑ a, x a i * u a j) = if i = j then 1 else 0

def Solid (z : Vec K) : Prop := ∀ i, z i ≠ 0

def Axis (z : Vec K) (i : Idx) : Prop := z i ≠ 0 ∧ ∀ j, j ≠ i → z j = 0

theorem Axis.eq_smul_coord {z : Vec K} {i : Idx} (h : Axis z i) :
    z = z i • coord i := by
  funext j
  by_cases hj : j = i
  · simp [hj, coord]
  simp [coord, hj, h.2 j hj]

theorem Axis.dot {z : Vec K} {i : Idx} (h : Axis z i) (w : Vec K) :
    w ⬝ᵥ z = w i * z i := by
  exact Fintype.sum_eq_single i (fun j hj ↦ by simp [h.2 j hj])

namespace Frame

def ofMatrix (X : Mat K) (hx : X.det ≠ 0) : Frame K where
  x := column X
  u := fun a ↦ X⁻¹ a
  dual a b := by
    have h := congrFun (congrFun (X.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hx)) a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    exact h
  complete i j := by
    have h := congrFun (congrFun (X.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hx)) i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    exact h

variable (X : Frame K)

def flip : Frame K where
  x := X.u
  u := X.x
  dual a b := by
    rw [dotProduct_comm, X.dual]
    simp only [eq_comm (a := b) (b := a)]
  complete i j := by
    simp_rw [mul_comm (X.u _ _)]
    rw [X.complete]
    simp only [eq_comm (a := j) (b := i)]

def proj (a : Idx) : Mat K := Matrix.of (fun i j ↦ X.x a i * X.u a j)

def profile (a : Idx) : Vec K := fun i ↦ X.x a i * X.u a i

def Coordinate : Prop := ∃ p : Perm, ∀ a, Axis (X.x a) (p a)

def Dense : Prop := ∀ a, Solid (X.x a)

theorem trace (a : Idx) : ∑ i, X.profile a i = 1 := by
  change X.x a ⬝ᵥ X.u a = 1
  rw [dotProduct_comm, X.dual, if_pos rfl]

theorem profile_sum (i : Idx) : ∑ a, X.profile a i = 1 := by
  simpa [profile] using X.complete i i

theorem dot_self (a : Idx) : X.u a ⬝ᵥ X.x a = 1 := by
  rw [X.dual, if_pos rfl]

theorem dot_other {a b : Idx} (h : a ≠ b) : X.u a ⬝ᵥ X.x b = 0 := by
  rw [X.dual, if_neg h]

theorem exists_ne_zero (a : Idx) : ∃ i, X.x a i ≠ 0 := by
  by_contra! h
  have he := X.dot_self a
  simp [dotProduct, h] at he

theorem axis_dual {a i : Idx} (h : Axis (X.x a) i) :
    X.u a i * X.x a i = 1 := by
  rw [← h.dot, X.dot_self]

theorem axis_zero {a i b : Idx} (h : Axis (X.x a) i) (hba : b ≠ a) :
    X.u b i = 0 := by
  have he := X.dot_other hba
  rw [h.dot] at he
  exact (mul_eq_zero.mp he).resolve_right h.1

theorem axis_inj {a b i : Idx} (ha : Axis (X.x a) i) (hb : Axis (X.x b) i) :
    a = b := by
  by_contra hab
  have he := X.axis_dual ha
  simp [X.axis_zero hb hab] at he

theorem coordinate_of_axes (h : ∀ a, ∃ i, Axis (X.x a) i) : X.Coordinate := by
  choose p hp using h
  have hi : Function.Injective p := by
    intro a b he
    apply X.axis_inj (hp a)
    rw [he]
    exact hp b
  exact ⟨Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr ⟨hi, rfl⟩), hp⟩

theorem proportion {a b : Idx} {c : K} (h : ∀ i, X.x a i = c * X.x b i) : a = b := by
  by_contra hab
  have he := X.dot_self a
  have hx : X.x a = c • X.x b := funext h
  simp [hx, dotProduct_smul, X.dot_other hab] at he

theorem resolve (z : Vec K) : (∑ a, (X.u a ⬝ᵥ z) • X.x a) = z := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, sum_mul]
  rw [sum_comm]
  simp_rw [show ∀ a j, X.u a j * z j * X.x a i = X.x a i * X.u a j * z j from
    fun _ _ ↦ by ring, ← sum_mul, X.complete]
  simp

def res (I : Finset Idx) (v : Vec K) : (I → K) := fun i ↦ v i

theorem dim_bound (I : Finset Idx) (D : Finset (I → K))
    (h : ∀ a, res I (X.x a) ∈ Submodule.span K (D : Set (I → K))) :
    #I ≤ #D := by
  have hs : Submodule.span K (D : Set (I → K)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro w
    let z : Vec K := Function.extend Subtype.val w 0
    have he : (∑ a, (X.u a ⬝ᵥ z) • res I (X.x a)) = w := by
      funext i
      have hi := congrFun (X.resolve z) i.val
      rw [show z i.val = w i from Subtype.val_injective.extend_apply w 0 i] at hi
      simpa only [Finset.sum_apply, Pi.smul_apply, res] using hi
    rw [← he]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (h a)
  have hd := finrank_span_finset_le_card (R := K) D
  change finrank K (Submodule.span K (D : Set (I → K))) ≤ #D at hd
  rw [hs, finrank_top, finrank_pi, Fintype.card_coe] at hd
  exact hd

theorem dim_one (I J : Finset Idx) (v : Vec K)
    (h : ∀ a ∈ J, ∃ c : K, ∀ i ∈ I, X.x a i = c * v i) :
    #I + #J ≤ 6 := by
  let D := Jᶜ.image (fun a ↦ res I (X.x a))
  have hb : #I ≤ #(insert (res I v) D) := by
    apply X.dim_bound
    intro a
    by_cases ha : a ∈ J
    · obtain ⟨c, hc⟩ := h a ha
      have he : res I (X.x a) = c • res I v := funext (fun i ↦ hc i i.property)
      rw [he]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · apply Submodule.subset_span
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_compl.mpr ha))
  have hc := card_compl_add_card J
  rw [Fintype.card_fin] at hc
  have hd : #D ≤ #Jᶜ := card_image_le
  have hi := card_insert_le (res I v) D
  omega

theorem dim_zero (I J : Finset Idx) (h : ∀ a ∈ J, ∀ i ∈ I, X.x a i = 0) :
    #I + #J ≤ 5 := by
  let D := Jᶜ.image (fun a ↦ res I (X.x a))
  have hb : #I ≤ #D := by
    apply X.dim_bound
    intro a
    by_cases ha : a ∈ J
    · have he : res I (X.x a) = 0 := funext (fun i ↦ h a ha i i.property)
      rw [he]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span (mem_image_of_mem _ (mem_compl.mpr ha))
  have hc := card_compl_add_card J
  rw [Fintype.card_fin] at hc
  have hd : #D ≤ #Jᶜ := card_image_le
  omega

theorem dim_two (I : Finset Idx) (v w : Vec K)
    (h : ∀ a, ∃ c d : K, ∀ i ∈ I, X.x a i = c * v i + d * w i) :
    #I ≤ 2 := by
  have hb : #I ≤ #({res I v, res I w} : Finset (I → K)) := by
    apply X.dim_bound
    intro a
    obtain ⟨c,d,he⟩ := h a
    have hf : res I (X.x a) = c • res I v + d • res I w := funext (fun i ↦ he i i.property)
    rw [hf]
    apply Submodule.add_mem
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  exact hb.trans ((card_insert_le _ _).trans (by simp))

end Frame
end Rota.Field5
