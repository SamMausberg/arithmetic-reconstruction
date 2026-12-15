import Arithmetic.Arrangements.Curves.ElmShortTies
import Arithmetic.Arrangements.Curves.ElmAssembly

/-! Explicit separation in dimension vector (8,14). -/
noncomputable section
namespace Elm.Shorter
open Orbit Volume Affine
variable {K : Type} [Field K] [Cubic K]

theorem trivialize {W : Rep K} {n : ℕ} {I : Ideal (R K)}
    (h : Carries (Sections W) n I) (k : ℕ) :
    Carries (Sections (copiesWith (B K) W k)) (n+2*k) I := by
  induction k with
  | zero => simpa [copiesWith]
  | succ k ih =>
    rw [copiesWith,show n + 2 * (k+1) = n + 2*k+1+1 by omega]
    exact (add_free (add_free ih (by decide : 2 ≤ 6)) (by decide : 2 ≤ 2)).iso
      (by_iso _ ((M K 2).assoc (M K 6) _).symm).some

theorem twisted {t : Dot K} (hy : t.y ≠ 0) {W : Rep K} {n : ℕ} {I : Ideal (R K)}
    (h : Carries (Sections W) n I) (k : ℕ) :
    Carries (Sections (copiesWith (A t) W k)) (n+2*k) (J t.flip ^ k * I) := by
  induction k with
  | zero => simpa [copiesWith]
  | succ k ih =>
    rw [copiesWith,show n + 2 * (k+1) = n + 2*k+1+1 by omega,pow_succ',mul_assoc]
    have ht := prepend (B:=N t 4)
      (recovered t (by decide : 3 ≤ 4) hy)
      (ih.ideal (nonzero t.flip))
    exact (add_free ht (by decide : 2 ≤ 4)).iso
      (by_iso _ ((M K 4).assoc (N t 4) _).symm).some

theorem necessary [DecidableEq K] {t : Dot K} (hy : t.y ≠ 0) (o : Orders t) (r : Orders t.flip)
    {k : ℕ} (h : Pre (k • cl (A t)) (k • cl (B K))) : k • t.pt = 0 := by
  haveI := affine K
  have heq : EqualTests (A t) (B K) (var K) := by
    intro V _ _ _ _ _
    exact tie V hy o r
  obtain ⟨W,⟨e⟩⟩ := balance (var K) k heq h
  haveI := finite_sections W
  obtain ⟨n,I,hi,hw⟩ := Volume.choose (R K) (Sections W)
  have hn : J t.flip ^ k * I ≠ ⊥ :=
    mul_ne_zero (pow_ne_zero k (nonzero t.flip)) hi
  obtain ⟨a,b,ha,hb,he⟩ := Volume.scale ((trivialize hw k).iso e.symm) (twisted hy hw k) hn
  exact obstruction hi ha hb he

theorem order {t : Dot K} (he : Endless t) : Orders t := by
  classical
  exact fun X => compare X he

theorem no_virtual {t : Dot K} (he : Endless t) {k : ℕ} (hk : 0 < k) :
    ¬ Pre (k • cl (A t)) (k • cl (B K)) := by
  classical
  intro h
  exact he (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨k,hk,necessary he.nonzero (order he) (order he.flip) h⟩)

theorem separation {t : Dot K} (he : Endless t) :
    (∀ X, h (A t) X ≤ h (B K) X) ∧ (∀ k : ℕ, 0 < k →
      ¬ Pre (k • cl (A t)) (k • cl (B K))) :=
  ⟨order he,fun _ hk => no_virtual he hk⟩

end Elm.Shorter
