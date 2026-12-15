import Arithmetic.Arrangements.Curves.ElmObserve

/-! Hom equality holds over every finite module placed on the curve,
including the nonreduced ones. The two signs give a dimension squeeze. -/
noncomputable section
namespace Elm
open Module Orbit
variable {K V : Type} [Field K] [Cubic K] [AddCommGroup V] [Module K V] [Module (R K) V]
  [IsScalarTower K (R K) V] (p : Dot K) {d : ℕ} (hd : 3 ≤ d)

def join : Measurements (twist p d) K V × Measurements (twist p.flip d) K V →ₗ[K] V × V :=
  (observe p hd).comp (LinearMap.fst K _ _) - (observe p.flip hd).comp (LinearMap.snd K _ _)

theorem joint (hy : p.y ≠ 0) (h2 : (2:K) ≠ 0) : Function.Injective (join (V:=V) p hd) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨u,v⟩ h
  have he : observe p hd u = observe p.flip hd v := sub_eq_zero.mp h
  have h₁ := relation₁ p hd u
  have h₂ := relation₂ p hd u
  have h₃ := relation₁ p.flip hd v
  have h₄ := relation₂ p.flip hd v
  rw [←he,flip_x,flip_y] at h₃ h₄
  have kill (x : V) (h : c (2*p.y) • x = 0) : x = 0 := by
    rw [c,IsScalarTower.algebraMap_smul] at h
    exact (smul_eq_zero.mp h).resolve_left (mul_ne_zero h2 hy)
  have hz : observe p hd u = 0 := by
    apply Prod.ext
    · apply kill
      have hz' : c (2*p.y) = vert (-p.y) - vert p.y := by
        simp only [c,vert,map_neg,map_mul,map_ofNat]; ring
      rw [hz',sub_smul,h₃,h₁,sub_self]
    · apply kill
      have hz' : c (2*p.y) = (Y₀ K + c p.y) - (Y₀ K + c (-p.y)) := by
        simp only [c,map_neg,map_mul,map_ofNat]; ring
      rw [hz',sub_smul,h₂,h₄,sub_self]
  have hu : u = 0 := observe_injective (V:=V) (L:=K) p hd (hz.trans (map_zero _).symm)
  have hv : v = 0 := observe_injective (V:=V) (L:=K) p.flip hd
    ((he.symm.trans hz).trans (map_zero _).symm)
  exact Prod.ext hu hv

variable [Module.Finite K V]

include hd in
theorem bounded (V : Type) [AddCommGroup V] [Module K V] [Module (R K) V]
    [IsScalarTower K (R K) V] [Module.Finite K V] (hy : p.y ≠ 0) :
    h (N p d) (test K V) + h (N p.flip d) (test K V) ≤ finrank K V + finrank K V := by
  have h := LinearMap.finrank_le_finrank_of_injective (joint p (V:=V) hd hy (not_two K))
  rw [finrank_prod,finrank_prod] at h
  exact h

theorem equal (V : Type) [AddCommGroup V] [Module K V]
    [Module (R K) V] [IsScalarTower K (R K) V] [Module.Finite K V]
    {t : Dot K} (he : Endless t) :
    h (left K) (test K V) = h (right t) (test K V) := by
  classical
  have hu := bounded t (by decide : 3 ≤ 3) V he.nonzero
  have hm := compare (test K V) he
  have hn := compare (test K V) he.flip
  have h₇ := h_free (K:=K) (V:=V) (by decide : 2 ≤ 7)
  have h₁₁ := h_free (K:=K) (V:=V) (by decide : 2 ≤ 11)
  simp only [left,right,h_both,h₇,h₁₁] at hm hn ⊢
  omega

end Elm
