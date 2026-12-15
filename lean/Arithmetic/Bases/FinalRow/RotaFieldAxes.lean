import Arithmetic.Bases.FinalRow.RotaFieldTriple

/-!
# Singleton and full columns

If each frame has a full column, each has at least three. Indeed, three
singleton directions in one frame would force all columns of the other
frame to be proportional on those three coordinates.
-/
open Matrix Finset
open scoped Classical

noncomputable section
namespace Rota.Field5.Two

variable {K : Type*} [Field K] {X Y : Frame K}

def axes (X : Frame K) : Finset Idx := univ.filter (fun i ↦ ∃ a, Axis (X.x a) i)
def solids (X : Frame K) : Finset Idx := univ.filter (fun a ↦ Solid (X.x a))

@[simp] theorem mem_axes {i : Idx} : i ∈ axes X ↔ ∃ a, Axis (X.x a) i := by
  simp [axes]

@[simp] theorem mem_solids {a : Idx} : a ∈ solids X ↔ Solid (X.x a) := by
  simp [solids]

theorem zero_on_axes {b i : Idx} (hb : Solid (Y.x b)) (hi : i ∈ axes Y) : Y.u b i = 0 := by
  obtain ⟨c, hc⟩ := mem_axes.mp hi
  apply Y.axis_zero hc
  intro he
  obtain ⟨j, hj⟩ := exists_ne i
  exact hb j (by rw [he]; exact hc.2 j hj)

variable (h2 : (2 : K) = 0) (ht : Twisted X Y)
include h2 ht

theorem solids_axes : 5 ≤ #(solids X) + #(axes X) := by
  have he : #(axes X)ᶜ + #(solids X)ᶜ ≤ 5 := by
    apply X.dim_zero
    intro a ha i hi
    have hna := mt mem_solids.mpr (mem_compl.mp ha)
    obtain ⟨j, hj⟩ := (column_type h2 ht a).resolve_left hna
    apply hj.2
    intro e
    exact mem_compl.mp hi (mem_axes.mpr ⟨a, e.symm ▸ hj⟩)
  have hs := card_compl5 (solids X)
  have ha := card_compl5 (axes X)
  omega

theorem dense_of_no_axes (h : ∀ i, i ∉ axes X) : X.Dense := by
  intro a
  rcases column_type h2 ht a with hs | ⟨i, hi⟩
  · exact hs
  exact (h i (mem_axes.mpr ⟨a, hi⟩)).elim

theorem dense_of_nonzero_profile {a : Idx} (ha : Solid (X.x a))
    (hp : Solid (X.profile a)) : X.Dense := by
  apply dense_of_no_axes h2 ht
  intro i hi
  exact hp i (by rw [Frame.profile, zero_on_axes ha hi, mul_zero])

theorem full_exists (hn : ¬ X.Coordinate) : ∃ a, Solid (X.x a) := by
  by_contra! h
  exact hn (X.coordinate_of_axes fun a ↦ (column_type h2 ht a).resolve_left (h a))

variable {a : Idx} (ha : Solid (X.x a))
include ha

theorem axis_product {m : K} (hl : Law X Y a m) {j k : Idx}
    (hj : j ∈ axes Y) (hk : k ∈ axes Y) (hjk : j ≠ k) :
    X.profile a j * X.profile a k = m := by
  obtain ⟨c, hc⟩ := mem_axes.mp hk
  obtain ⟨d, hd⟩ := mem_axes.mp hj
  have hcd : c ≠ d := by
    intro e
    exact hc.1 (by rw [e]; exact hd.2 _ hjk.symm)
  have hz (i : Idx) (hi : i ≠ k) : ratio X Y a c i = 0 := by simp [ratio, hc.2 i hi]
  have hw : weight X Y a c j = 0 := by simp [weight, Y.axis_zero hd hcd]
  have he := hl c j
  have hsum : total (ratio X Y a c) = ratio X Y a c k :=
    Fintype.sum_eq_single k hz
  rw [rho, hw, add_zero, hz _ hjk, zero_add, hsum] at he
  have hone : X.profile a k * ratio X Y a c k = 1 := by
    have h := ratio_dot h2 ht ha c
    rw [dotProduct, Fintype.sum_eq_single k (fun i hi ↦ by rw [hz i hi, mul_zero])] at h
    exact h
  rw [he]
  linear_combination m * hone

theorem axis_equal (hJ : 3 ≤ #(axes Y)) {i j : Idx} (hi : i ∈ axes Y) (hj : j ∈ axes Y) :
    X.profile a i = X.profile a j := by
  obtain ⟨m, hm, hl⟩ := slope h2 ht ha
  obtain ⟨k, hk, hki, hkj⟩ := avoid_pair hJ i j
  have hi' := axis_product h2 ht ha hl hi hk hki.symm
  have hj' := axis_product h2 ht ha hl hj hk hkj.symm
  exact mul_right_cancel₀ (right_ne_zero_of_mul (hi'.trans_ne hm)) (hi'.trans hj'.symm)

theorem ratio_axes (hJ : 3 ≤ #(axes Y)) {b : Idx} (hb : Solid (Y.x b))
    {i j : Idx} (hi : i ∈ axes Y) (hj : j ∈ axes Y) :
    ratio X Y a b i = ratio X Y a b j := by
  obtain ⟨m, hm, hl⟩ := slope h2 ht ha
  have hr (k : Idx) (hk : k ∈ axes Y) :
      X.profile a k = m * (ratio X Y a b k + total (ratio X Y a b)) := by
    simpa [rho, weight, zero_on_axes hb hk] using hl b k
  have he := axis_equal h2 ht ha hJ hi hj
  rw [hr i hi, hr j hj] at he
  exact add_right_cancel (mul_left_cancel₀ hm he)

omit ha in
theorem axes_bound {b : Idx} (hb : Solid (Y.x b)) : #(axes Y) ≤ 2 := by
  by_contra! h
  obtain ⟨i, hi⟩ := card_pos.mp (lt_trans (by decide : 0 < 2) h)
  have hd : #(axes Y) + #(univ : Finset Idx) ≤ 6 := by
    apply X.dim_one _ _ (Y.x b)
    intro c _
    rcases column_type h2 ht c with hc | ⟨j, hj⟩
    · refine ⟨(ratio X Y c b i * overlap X Y c b)⁻¹, ?_⟩
      intro k hk
      rw [ratio_val h2 ht hc b k, ratio_axes h2 ht hc h hb hk hi]
      have hr := ratio_ne h2 ht hc hb i
      have ho := nonzero h2 ht c b
      field_simp
    · refine ⟨0, ?_⟩
      intro k hk
      rw [zero_mul]
      apply hj.2
      intro e
      obtain ⟨d, hd⟩ := mem_axes.mp hk
      exact disjoint_axes h2 ht (e.symm ▸ hj) hd
  rw [card5] at hd
  omega

theorem solids_bound : 3 ≤ #(solids X) := by
  have h := axes_bound h2 ht.swap ha
  have hs := solids_axes h2 ht
  omega

end Rota.Field5.Two
