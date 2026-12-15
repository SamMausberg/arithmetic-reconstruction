import Arithmetic.Arrangements.Curves.ElmThree

/-! Detecting a section by the indicated generators. -/
noncomputable section
namespace Elm
open Polynomial WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
variable {K : Type} [Field K] [Cubic K]

theorem poly_into (D : Submodule K (R K)) (m : R K) (p : K[X]) {n : ℕ}
    (hp : p ∈ degreeLT K n) (hw : ∀ i : ℕ, i < n → X₀ K ^ i * m ∈ D) :
    p • m ∈ D := by
  by_cases h : p = 0
  · rw [h,zero_smul]; exact D.zero_mem
  have hn := (natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp hp)
  rw [as_sum_range_C_mul_X_pow' p hn,Finset.sum_smul]
  refine D.sum_mem fun i hi => ?_
  rw [smul,map_mul,map_pow]
  have he : c (p.coeff i) * X₀ K ^ i * m = p.coeff i • (X₀ K ^ i * m) := by
    rw [Algebra.smul_def,mul_assoc]
  exact he.symm ▸ D.smul_mem (p.coeff i) (hw i (Finset.mem_range.mp hi))

theorem all_into (D : Submodule K (R K)) {d : ℕ} (hd : 1 ≤ d)
    (hx : ∀ i : ℕ, 2*i ≤ d → X₀ K ^ i ∈ D)
    (hy : ∀ i : ℕ, 2*i+3 ≤ d → X₀ K ^ i * Y₀ K ∈ D) :
    plain K d ≤ D := by
  intro u hu
  obtain ⟨p,q,rfl⟩ := split u
  obtain ⟨hp,hq⟩ := (within _ _ hd).mp hu
  exact D.add_mem (poly_into D 1 p hp (fun i hi => by rw [mul_one]; exact hx i (by omega)))
    (poly_into D (Y₀ K) q hq (fun i hi => hy i (by omega)))

theorem pole_pow (K : Type) [Field K] [Cubic K] (i : ℕ) : pole (X₀ K ^ i) = ↑(2*i) := by
  induction i with
  | zero => rw [pow_zero,pole_one,mul_zero,Nat.cast_zero]
  | succ i h => rw [pow_succ,pole_mul,h,pole_x,Nat.mul_succ,Nat.cast_add,Nat.cast_ofNat]

theorem free_into (D : Submodule K (R K)) {d : ℕ} (hd : 2 ≤ d)
    (hs : ∀ a ∈ D, a ∈ plain K d → ∀ i, var K i * a ∈ D) (h : 1 ∈ D) :
    plain K (d+3) ≤ D := by
  have hx (i : ℕ) (hi : 2*i ≤ d+2) : X₀ K ^ i ∈ D := by
    induction i with
    | zero => rwa [pow_zero]
    | succ i ih =>
      rw [pow_succ']
      exact hs _ (ih (by omega)) ((plain_iff _ _).mpr
        (by rw [pole_pow]; exact_mod_cast (show 2*i ≤ d by omega))) 1
  have hy (i : ℕ) (hi : 2*i+3 ≤ d+3) : X₀ K ^ i * Y₀ K ∈ D := by
    rw [mul_comm]
    exact hs _ (hx i (by omega)) ((plain_iff _ _).mpr
      (by rw [pole_pow]; exact_mod_cast (show 2*i ≤ d by omega))) 2
  apply all_into D (by omega) _ hy
  intro i hi
  by_cases hlow : 2*i ≤ d+2
  · exact hx _ hlow
  let j := i-3
  have he : i = j+3 := by unfold j; omega
  have hj : 2*j+3 ≤ d := by omega
  have hv : X₀ K ^ j * Y₀ K ∈ plain K d := (plain_iff _ _).mpr (by
    rw [pole_mul,pole_pow,pole_y]; exact_mod_cast hj)
  have hstep := hs _ (hy j (by omega)) hv 2
  rw [v2] at hstep
  rw [he,show X₀ K ^ (j+3) = Y₀ K * (X₀ K ^ j * Y₀ K) -
      c₁ K • (X₀ K ^ (j+1)) - c₀ K • (X₀ K ^ j) by
    rw [pow_add,pow_succ,Algebra.smul_def,Algebra.smul_def]
    linear_combination -X₀ K ^ j * curve K]
  exact D.sub_mem (D.sub_mem hstep (D.smul_mem _ (hx _ (by omega)))) (D.smul_mem _ (hx _ (by omega)))

theorem pointed_into (D : Submodule K (R K)) (p : Dot K) {d : ℕ} (hd : 1 ≤ d)
    (hs : ∀ a ∈ D, a ∈ pointed p d → ∀ i, var K i * a ∈ D)
    (h : horiz p.x ∈ D) (g : vert p.y ∈ D) : pointed p (d+3) ≤ D := by
  let reduce : R K →ₗ[K] R K :=
    LinearMap.id - (Algebra.linearMap K (R K)).comp (ev p).toLinearMap
  have hr (r : R K) : reduce r = r - c (ev p r) := rfl
  have ht : plain K (d+1+3) ≤ D.comap reduce := by
    apply free_into _ (by omega)
    · intro x hx hw i
      have hu : reduce x ∈ pointed p d := by
        rw [hr,pointed_iff]
        exact ⟨(pole_sub _ _).trans (max_le hw (pole_scalar _ _)),
          by rw [map_sub,ev_c,sub_self]⟩
      have hv : reduce (var K i) ∈ D := by
        rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
        · rw [v0,hr,map_one,c,map_one,sub_self]; exact D.zero_mem
        · rw [v1,hr,ev_x]; exact h
        · rw [v2,hr,ev_y]; exact g
      rw [Submodule.mem_comap]
      convert D.add_mem (hs _ hx hu i) (D.smul_mem (ev p x) hv) using 1
      simp only [hr,Algebra.smul_def,c,map_mul]
      ring
    · rw [Submodule.mem_comap,hr,map_one,c,map_one,sub_self]; exact D.zero_mem
  intro u hu
  have hw : u ∈ plain K (d+1+3) :=
    (show d+3+1 = d+1+3 by omega) ▸ (show u ∈ plain K (d+3+1) from hu.1)
  have hu' : reduce u ∈ D := ht hw
  rw [hr,show ev p u = 0 from hu.2,c,map_zero,sub_zero] at hu'
  exact hu'

end Elm
