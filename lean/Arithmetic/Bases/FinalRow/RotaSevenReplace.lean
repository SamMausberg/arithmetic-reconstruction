import Arithmetic.Bases.FinalRow.RotaSevenProducts

/-! When two projected rows remain fixed, the third is confined to a line. -/
noncomputable section
namespace Rota.Seven
open Matrix Set
open scoped Classical

variable {K : Type*} [Field K] {I : Type*}

variable {A B C : Mat K} {p q : Perm} {i j k : Tri}

theorem Bad.fixed_first (h : Bad A 1) (g : Bad C 1)
    (ha : A.det ≠ 0) (h1 : C 1 = A 1) (h2 : C 2 = A 2) : ∃ c : K, C 0 = c • A 0 := by
  let c := C 0 1 / A 0 1
  have hc : C 0 1 = c * A 0 1 := (div_mul_cancel₀ _ (h.full ha 0 1)).symm
  have hf := g.parity.pos₁
  have hg := g.parity.pos₂
  rw [h1,h2,hc] at hf hg
  refine ⟨c,?_⟩
  funext i
  fin_cases i
  · change C 0 0 = c * A 0 0
    apply mul_right_cancel₀ (h.full ha 2 2)
    apply mul_right_cancel₀ (h.full ha 1 1)
    linear_combination c * h.parity.pos₂ - hg
  · exact hc
  change C 0 2 = c * A 0 2
  apply mul_right_cancel₀ (h.full ha 2 1)
  apply mul_right_cancel₀ (h.full ha 1 0)
  linear_combination hf - c * h.parity.pos₁

theorem Bad.fixed (h : Bad A 1) (g : Bad C 1) (ha : A.det ≠ 0)
    (i : Tri) (he : ∀ j, j ≠ i → C j = A j) : ∃ c : K, C i = c • A i := by
  let e := Equiv.swap (0 : Tri) i
  have hn (j : Tri) (hj : j ≠ 0) : e j ≠ i := by
    intro ht
    exact hj (e.injective (ht.trans (Equiv.swap_apply_left (0 : Tri) i).symm))
  have hs (j : Tri) (hj : j ≠ 0) : C.submatrix e id j = A.submatrix e id j := by
    change C (e j) = A (e j)
    exact he _ (hn _ hj)
  obtain ⟨c,hc⟩ := (h.perm e).fixed_first (g.perm e) (det_rows ha _)
    (hs 1 (by decide)) (hs 2 (by decide))
  change C (e 0) = c • A (e 0) at hc
  rw [show e 0 = i from Equiv.swap_apply_left _ _] at hc
  exact ⟨c,hc⟩

theorem Bad.restrict (h : Bad A B) (g : Bad C B) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (i : Tri) (he : ∀ j, j ≠ i → C j = A j) : ∃ c : K, C i = c • A i := by
  have hs (j : Tri) (hj : j ≠ i) : (C * B⁻¹) j = (A * B⁻¹) j := by
    change C j ᵥ* B⁻¹ = A j ᵥ* B⁻¹
    rw [he _ hj]
  obtain ⟨c,hc⟩ := (h.axes hb).fixed (g.axes hb)
    (by rw [det_mul]; exact mul_ne_zero ha (inv_det hb)) i hs
  refine ⟨c,?_⟩
  apply vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (inv_det hb)))
  simp only [smul_vecMul]
  exact hc

end Rota.Seven
