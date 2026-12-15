import Arithmetic.Arrangements.Curves.ElmDouble
import Arithmetic.Arrangements.Curves.ElmEight
import Mathlib.Algebra.Algebra.Rat

/-! Transport to every field of characteristic zero. -/
noncomputable section
namespace Elm.Mordell
attribute [local instance] model
open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type} [Field K] [CharZero K] [DecidableEq K]

def Large (W : WeierstrassCurve.Affine K) :=
  ∀ h : W.Nonsingular 3 5, ¬IsOfFinAddOrder (Point.some h)

theorem base (K : Type) [Field K] [CharZero K] :
    ((E ℚ).baseChange K).toAffine = E K := by
  ext <;> simp [WeierstrassCurve.baseChange,E,WeierstrassCurve.map,model,c₁,c₀]

omit [CharZero K] in
theorem push {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hi : Function.Injective f) {x : A} (h : ¬ IsOfFinAddOrder x) :
    ¬ IsOfFinAddOrder (f x) := by
  intro h'
  obtain ⟨n,hn,e⟩ := h'.exists_nsmul_eq_zero
  rw [← map_nsmul,←map_zero f] at e
  exact h (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,hi e⟩)

theorem large (K : Type) [Field K] [CharZero K] [DecidableEq K] : Large (E K) := by
  have h : ∃ a : ((E ℚ).baseChange ℚ).toAffine.Nonsingular 3 5,
      ¬IsOfFinAddOrder (Point.some a) := by
    rw [base]
    exact ⟨ok (mark ℚ).h,unbounded⟩
  obtain ⟨a,h⟩ := h
  let i := Algebra.ofId ℚ K
  have hb := push (Point.map (W' := E ℚ) i) (Point.map_injective i) h
  rw [←base]
  intro b
  have he : Point.map (W' := E ℚ) i (Point.some a) = Point.some b := by
    rw [Point.map_some,Point.some.injEq]
    norm_num
  exact he ▸ hb

theorem infinite (K : Type) [Field K] [CharZero K] [DecidableEq K] :
    ¬IsOfFinAddOrder (T K) := large K (ok (mark K).h)


theorem endless (K : Type) [Field K] [CharZero K] : Endless (mark K) :=
  by intro _; exact infinite K

theorem fourteen (K : Type) [Field K] [CharZero K] :
    Shorter.Orders (mark K) ∧ (∀ k : ℕ, 0 < k →
      ¬ Orbit.Pre (k • Orbit.cl (Shorter.A (mark K))) (k • Orbit.cl (Shorter.B K))) :=
  Shorter.separation (endless K)

end Elm.Mordell
