import Arithmetic.Rank.Decidability.RankSigmaCriterion
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Topology.Algebra.Polynomial

/-!
Signed Horner coefficients give an effective enumeration of integer
polynomials, with a primitive recursive small-residual test at rational
certificates. Leading zeros may be retained.
-/
namespace RankUniversal.Postfix.Horner
open Primrec Coeff _root_.Polynomial
noncomputable section

abbrev Code := List Signed

def integer (s : Signed) : ℤ := (s.1:ℤ) - s.2

theorem integer_surj : Function.Surjective integer := by
  intro z
  refine ⟨(z.toNat,(-z).toNat),?_⟩
  change (z.toNat:ℤ) - ((-z).toNat:ℤ) = z
  omega

theorem integer_add (x y : Signed) : integer (plus x y) = integer x + integer y := by
  simp [plus,integer]
  ring

theorem integer_zero (x : Signed) : integer x = 0 ↔ x.1 = x.2 := by
  simp [integer,sub_eq_zero]

def poly : Code → _root_.Polynomial ℤ
  | [] => 0
  | x::l => poly l * X + C (integer x)

theorem onto : Function.Surjective poly := by
  intro p
  induction p using _root_.Polynomial.recOnHorner with
  | M0 => exact ⟨[],rfl⟩
  | MC p a _ _ h =>
    obtain ⟨v,rfl⟩ := integer_surj a
    obtain ⟨l,rfl⟩ := h
    cases l with
    | nil => exact ⟨[v],by simp [poly]⟩
    | cons x l =>
      exact ⟨plus x v::l,by simp [poly,integer_add,add_assoc]⟩
  | MX p _ h =>
    obtain ⟨l,rfl⟩ := h
    exact ⟨(0,0)::l,by simp [poly,integer]⟩

theorem zero (x : Signed) (l : Code) :
    poly (x::l) = 0 ↔ integer x = 0 ∧ poly l = 0 := by
  constructor
  · intro h
    have hx : integer x = 0 := by
      simpa [poly] using congrArg (eval (0:ℤ)) h
    rw [poly,hx,map_zero,add_zero] at h
    exact ⟨hx,(mul_eq_zero.mp h).resolve_right X_ne_zero⟩
  · rintro ⟨hx,hl⟩
    simp [poly,hx,hl]

theorem nonzero (l : Code) : poly l ≠ 0 ↔ ∃ x ∈ l, x.1 ≠ x.2 := by
  induction l with
  | nil => simp [poly]
  | cons x l ih =>
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,ne_eq,zero,integer_zero]
    have hi : ¬ poly l = 0 ↔ ∃ x ∈ l, ¬ x.1 = x.2 := ih
    rw [←hi]
    tauto

theorem nonzero_prim : PrimrecPred (fun l : Code => poly l ≠ 0) :=
  (Primrec.eq.comp fst snd).not.exists_mem_list.of_eq (fun l => (nonzero l).symm)

abbrev Pair := Signed × ℕ

def update (w : Witness) (x : Signed) (p : Pair) : Pair :=
  (plus (times p.1 (w.2.1,0)) (times x (p.2*w.1,0)),p.2*w.1)

def calculate (l : Code) (w : Witness) : Pair :=
  l.foldr (update w) ((0,0),1)

theorem calc_prim : Primrec₂ calculate := by
  have h : Primrec₂ (fun z : Code × Witness => fun p : Signed × Pair =>
      update z.2 p.1 p.2) := by
    have hw : Primrec (fun z : (Code × Witness) × Signed × Pair => z.1.2) :=
      snd.comp fst
    have hd := nat_mul.comp (snd.comp (snd.comp (snd (α := Code × Witness)
      (β := Signed × Pair)))) (fst.comp hw)
    exact Primrec₂.mk ((plus_prim.comp
      (times_prim.comp (fst.comp (snd.comp snd)) ((fst.comp (snd.comp hw)).pair (const 0)))
      (times_prim.comp (fst.comp snd) (hd.pair (const 0)))).pair hd)
  exact (list_foldr fst (const ((0,0),1)) h).to₂

def fn (l : Code) (t : ℝ) := aeval t (poly l)

theorem fn_cons (x : Signed) (l : Code) (t : ℝ) :
    fn (x::l) t = fn l t * t + signed ℝ x := by
  simp [fn,poly,integer,signed]

theorem calculation (l : Code) (w : Witness) (hw : 0 < w.1) :
    0 < (calculate l w).2 ∧ fn l (ratio w) =
      signed ℝ (calculate l w).1 / (calculate l w).2 := by
  induction l with
  | nil => simp [fn,poly,calculate,signed]
  | cons x l ih =>
    rw [fn_cons,ih.2,show calculate (x::l) w = update w x (calculate l w) from rfl]
    constructor
    · exact Nat.mul_pos ih.1 hw
    · have hp : (calculate l w).2 ≠ 0 := ih.1.ne'
      simp only [update,signed_plus,signed_times,Nat.cast_mul,ratio]
      rw [show signed ℝ (w.2.1,0) = w.2.1 by simp [signed],
        show signed ℝ ((calculate l w).2*w.1,0) = (calculate l w).2*(w.1:ℝ) by simp [signed]]
      field_simp
end
end RankUniversal.Postfix.Horner
