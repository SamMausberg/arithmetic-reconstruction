import Arithmetic.Arrangements.Curves.ElmCurve

/-! Orbit choices for a point of infinite order. -/
noncomputable section
namespace Elm
open WeierstrassCurve.Affine
variable {K : Type} [Field K] [Cubic K] {t : Dot K}

def Endless (t : Dot K) : Prop := ∀ [DecidableEq K], ¬IsOfFinAddOrder t.pt

namespace Endless

theorem flip (ht : Endless t) : Endless t.flip := by
  intro _
  rw [neg_pt]
  intro h
  obtain ⟨n,hn,he⟩ := h.exists_nsmul_eq_zero
  rw [smul_neg,neg_eq_zero] at he
  exact ht (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_,hn,he⟩)

variable [DecidableEq K]
theorem unique (ht : Endless t) : Function.Injective (fun n : ℤ => n • t.pt) :=
  injective_zsmul_iff_not_isOfFinAddOrder.mpr ht

theorem times (ht : Endless t) {n : ℤ} (hn : n ≠ 0) :
    ∃ p : Dot K, p.pt = n • t.pt :=
  coords _ (fun e => hn (ht.unique (e.trans (zero_smul ℤ t.pt).symm)))

theorem away (ht : Endless t) {m n : ℤ} {p q : Dot K} (hp : p.pt = m • t.pt) (hq : q.pt = n • t.pt)
    (he : m ≠ n) (hn : m ≠ -n) : p.x ≠ q.x :=
  x_ne _ _ (fun e => he (ht.unique (hp.symm.trans (e.trans hq))))
    (fun e => hn (ht.unique (by dsimp only; rw [←hp,e,hq,neg_smul])))

theorem height (ht : Endless t) {n : ℤ} {p : Dot K} (hp : p.pt = n • t.pt)
    (hn : n ≠ 0) : p.y ≠ 0 := by
  intro hy
  have e : p.pt = -p.pt := by rw [← neg_pt,pt_eq]; simp [hy]
  have h : n = -n := ht.unique (by dsimp only; rw [neg_smul,←hp,e.symm])
  omega

omit [DecidableEq K] in
theorem nonzero (ht : Endless t) : t.y ≠ 0 := by
  classical
  exact ht.height (one_zsmul _).symm one_ne_zero

end Endless
end Elm
