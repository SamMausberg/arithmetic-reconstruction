import Arithmetic.Bases.FinalRow.RotaFieldCBox

/-!
# Completing a vector prefix and allowing arbitrary coordinates

An independent system of hyperplane forms gives a nonzero transversal
on any further basis. The prefix condition is invariant under a common
invertible transformation and allows projective copies of ordinary
coordinate rows.
-/
open Matrix Function
open scoped Classical
noncomputable section
namespace Rota.Field5

variable {K : Type*} [Field K] {U V X Y Z : Mat K}
set_option maxRecDepth 6000

def Arranged (U V X Y Z : Mat K) : Prop :=
  ∃ p q s t u : Perm, ∀ i, box (column U (p i)) (column V (q i)) (column X (s i))
    (column Y (t i)) (column Z (u i)) ≠ 0

lemma transversal (M : Mat K) (h : M.det ≠ 0) : ∃ p : Perm, ∀ i, M i (p i) ≠ 0 := by
  rw [← Matrix.det_transpose,Matrix.det_apply'] at h
  obtain ⟨p,_,hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h' := right_ne_zero_of_mul hp
  exact ⟨p,fun i ↦ Finset.prod_ne_zero_iff.mp h' i (Finset.mem_univ _)⟩

theorem Prefix.complete (h : Prefix U V X Y) (hz : Z.det ≠ 0) : Arranged U V X Y Z := by
  obtain ⟨p,q,s,t,h⟩ := h
  have hh : (trial U V X Y p q s t * Z).det ≠ 0 := by
    rw [Matrix.det_mul]; exact mul_ne_zero h hz
  obtain ⟨u,hu⟩ := transversal _ hh
  exact ⟨p,q,s,t,u,fun i ↦ by simpa only [trial_mul] using hu i⟩

theorem Prefix.swap (h : Prefix U V X Y) : Prefix U V Y X := by
  obtain ⟨p,q,s,t,h⟩ := h
  have hh : trial U V Y X p q t s = -trial U V X Y p q s t := by
    ext i j
    exact box_swap _ _ _ _ _
  refine ⟨p,q,t,s,?_⟩
  rw [hh,Matrix.det_neg]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h

theorem Prefix.transform (h : Prefix U V X Y) {E : Mat K} (he : E.det ≠ 0) :
    Prefix (E*U) (E*V) (E*X) (E*Y) := by
  obtain ⟨p,q,s,t,h⟩ := h
  have hh := congrArg Matrix.det (trial_transform E U V X Y p q s t)
  have hh' := (Matrix.det_mul _ _).symm.trans (hh.trans (Matrix.det_smul _ _))
  have ht : (trial (E*U) (E*V) (E*X) (E*Y) p q s t).det * E.det ≠ 0 := by
    rw [hh']; exact mul_ne_zero (pow_ne_zero _ he) h
  exact ⟨p,q,s,t,left_ne_zero_of_mul ht⟩

lemma scaled_rows (A : Mat K) (f : Idx → K) (ha : A.det ≠ 0) (hf : ∀ i, f i ≠ 0) :
    (Matrix.of (fun i j ↦ f i * A i j)).det ≠ 0 := by
  rw [Matrix.det_mul_column]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hf i)) ha

theorem Prefix.axes_second (h : Prefix U 1 X Y) (hv : V.det ≠ 0)
    (ha : ∀ a, ∃ i, Axis (column V a) i) : Prefix U V X Y := by
  obtain ⟨p,q,s,t,h⟩ := h
  obtain ⟨π,hπ⟩ := (Frame.ofMatrix V hv).coordinate_of_axes ha
  let q' := q.trans π.symm
  have hq (i : Idx) : Axis (column V (q' i)) (q i) := by
    have hh := hπ (q' i)
    rw [show π (q' i) = q i from π.apply_symm_apply _] at hh
    exact hh
  let f (i : Idx) := V (q i) (q' i)
  have hh : trial U V X Y p q' s t =
      Matrix.of (fun i j ↦ f i * trial U 1 X Y p q s t i j) := by
    ext i j
    simp only [trial,Matrix.of_apply,column_one]
    rw [(hq i).eq_smul_coord,box_scale₁]
    rfl
  exact ⟨p,q',s,t,by rw [hh]; exact scaled_rows (trial U 1 X Y p q s t) f h (fun i ↦ (hq i).1)⟩

theorem Prefix.axes_third (h : Prefix U V 1 Y) (hx : X.det ≠ 0)
    (ha : ∀ a, ∃ i, Axis (column X a) i) : Prefix U V X Y := by
  obtain ⟨p,q,s,t,h⟩ := h
  obtain ⟨π,hπ⟩ := (Frame.ofMatrix X hx).coordinate_of_axes ha
  let s' := s.trans π.symm
  have hs (i : Idx) : Axis (column X (s' i)) (s i) := by
    have hh := hπ (s' i)
    rw [show π (s' i) = s i from π.apply_symm_apply _] at hh
    exact hh
  let f (i : Idx) := X (s i) (s' i)
  have hh : trial U V X Y p q s' t =
      Matrix.of (fun i j ↦ f i * trial U V 1 Y p q s t i j) := by
    ext i j
    simp only [trial,Matrix.of_apply,column_one]
    rw [(hs i).eq_smul_coord,box_scale₂]
    rfl
  exact ⟨p,q,s',t,by rw [hh]; exact scaled_rows (trial U V 1 Y p q s t) f h (fun i ↦ (hs i).1)⟩

theorem axes_prefix (hx : X.det ≠ 0) (hy : Y.det ≠ 0)
    (ha : ∀ a, ∃ i, Axis (column X a) i) (hf : Full Y) :
    Prefix 1 1 X Y := (coordinate_prefix hy hf).axes_third hx ha

theorem repeated_prefix (h : ∀ X Y : Mat K, X.det ≠ 0 → Y.det ≠ 0 → Prefix 1 1 X Y)
    (hu : U.det ≠ 0) (hv : V.det ≠ 0) (hx : X.det ≠ 0) (hy : Y.det ≠ 0)
    (hp : ∀ a, ∃ (b : Idx) (c : K), c ≠ 0 ∧ column V a = c • column U b) :
    Prefix U V X Y := by
  have hi := U.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hu)
  have hi' := U.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hu)
  have hi₀ : U⁻¹.det ≠ 0 := by
    have he := congrArg Matrix.det hi
    rw [Matrix.det_mul,Matrix.det_one] at he
    exact left_ne_zero_of_mul (he.symm ▸ one_ne_zero)
  have hv' {A : Mat K} (hA : A.det ≠ 0) : (U⁻¹ * A).det ≠ 0 := by
    rw [Matrix.det_mul]; exact mul_ne_zero hi₀ hA
  have ha : ∀ a, ∃ i, Axis (column (U⁻¹ * V) a) i := by
    intro a
    obtain ⟨b,c,hc,he⟩ := hp a
    refine ⟨b,?_⟩
    rw [column_mul,he,Matrix.mulVec_smul,← column_mul,hi,column_one]
    exact ⟨by simp [coord,hc],fun j hj ↦ by simp [coord,hj]⟩
  have hn := ((h _ _ (hv' hx) (hv' hy)).axes_second (hv' hv) ha).transform hu
  rwa [Matrix.mul_one,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
    hi',Matrix.one_mul,Matrix.one_mul,Matrix.one_mul] at hn

end Rota.Field5
