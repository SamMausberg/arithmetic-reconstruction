import Arithmetic.Arrangements.Curves.ElmPoint
import Arithmetic.Arrangements.Curves.ElmPole

/-! A chord through p, q, -t. -/
noncomputable section
namespace Elm
open WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing Polynomial
variable {K : Type} [Field K] [Cubic K] [DecidableEq K]

def slope' (p q : Dot K) := (E K).slope p.x q.x p.y q.y
def line (p q : Dot K) := c (slope' p q) * horiz p.x + c p.y
def F (p q : Dot K) := Y₀ K + line p q
def G (p q : Dot K) := Y₀ K - line p q

variable {p q t : Dot K}
theorem chord (hne : p.x ≠ q.x) (he : p.pt + q.pt = t.pt) :
    (E K).addX p.x q.x (slope' p q) = t.x ∧
      (E K).addY p.x q.x p.y (slope' p q) = t.y := by
  rw [Dot.pt,Dot.pt,Point.add_of_X_ne hne,Dot.pt,Point.some.injEq] at he
  exact he

theorem weight_line (p q : Dot K) : pole (line p q) ≤ 2 := by
  apply (pole_add _ _).trans
  rw [pole_mul,pole_horiz]
  exact max_le (by simpa using add_le_add_right (pole_const (slope' p q)) 2)
    ((pole_const _).trans (by norm_num))

theorem weight_F (p q : Dot K) : pole (F p q) ≤ 3 :=
  (pole_add _ _).trans (max_le (pole_y _).le ((weight_line _ _).trans (by norm_num)))

theorem weight_G (p q : Dot K) : pole (G p q) ≤ 3 :=
  (pole_sub _ _).trans (max_le (pole_y _).le ((weight_line _ _).trans (by norm_num)))

theorem factors (hne : p.x ≠ q.x) (he : p.pt + q.pt = t.pt) :
    F p q * G p q = horiz p.x * horiz q.x * horiz t.x := by
  have h := CoordinateRing.C_addPolynomial_slope (ok p.h).1 (ok q.h).1 (fun h => hne h.1)
  rw [CoordinateRing.C_addPolynomial, map_mul,lineX,lineX,lineX] at h
  have hx := (chord hne he).1
  have hl : mk (E K) (C (linePolynomial p.x p.y (slope' p q))) = line p q := by
    simp only [linePolynomial,map_add,map_mul,map_sub]
    rfl
  have hn : mk (E K) (E K).negPolynomial = -Y₀ K := by
    simp only [negPolynomial,show (E K).a₁ = 0 from rfl,show (E K).a₃ = 0 from rfl,
      map_zero,zero_mul,zero_add,sub_zero,map_neg]
  unfold slope' at hl
  change mk (E K) _ * mk (E K) _ = - (horiz p.x * horiz q.x *
    horiz ((E K).addX p.x q.x (slope' p q))) at h
  rw [hx,map_sub,map_sub,hl,hn] at h
  change (Y₀ K - line p q)*(-Y₀ K - line p q) = _ at h
  rw [F,G]
  linear_combination -h

theorem through_p (p q : Dot K) : ev p.flip (F p q) = 0 := by
  simp only [F,line,horiz,map_add,map_mul,map_sub,ev_x,ev_c,ev_y,flip_x,flip_y]; ring

theorem at_q (hne : p.x ≠ q.x) : ev q (line p q) = q.y := by
  simp only [line,horiz,map_add,map_mul,map_sub,ev_x,ev_c,slope',slope_of_X_ne hne]
  field_simp [sub_ne_zero.mpr hne]
  ring

theorem through_q (hne : p.x ≠ q.x) : ev q (G p q) = 0 := by
  rw [G,map_sub,ev_y,at_q hne,sub_self]

theorem through_neg_q (hne : p.x ≠ q.x) : ev q.flip (F p q) = 0 := by
  have eq : ev q.flip (line p q) = ev q (line p q) := by
    simp only [line,horiz,map_add,map_mul,map_sub,ev_x,ev_c,flip_x]
  rw [F,map_add,eq,at_q hne,ev_y,flip_y,neg_add_cancel]

theorem through_t (hne : p.x ≠ q.x) (he : p.pt + q.pt = t.pt) :
    ev t (F p q) = 0 ∧ ev t.flip (G p q) = 0 := by
  obtain ⟨hx,hy⟩ := chord hne he
  rw [addY,negAddY,negY,hx,show (E K).a₁ = 0 from rfl,
    show (E K).a₃ = 0 from rfl,zero_mul,sub_zero,sub_zero] at hy
  simp only [F,G,line,horiz,map_add,map_sub,map_mul,ev_x,ev_y,ev_c,flip_x,flip_y,←hy]
  constructor <;> ring

end Elm
