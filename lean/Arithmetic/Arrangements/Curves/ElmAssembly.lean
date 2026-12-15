import Arithmetic.Arrangements.Curves.ElmIdeal
import Arithmetic.Arrangements.Curves.ElmBalance
import Arithmetic.Arrangements.Curves.ElmEquality
import Arithmetic.Arrangements.Curves.ElmCancel
import Arithmetic.Arrangements.Curves.ElmProduct

/-! The comparison for the two small triples survives every Hom test,
yet no positive multiple even satisfies the virtual exact-sequence order. -/
noncomputable section
namespace Elm
open Module Orbit Volume Affine
variable {K : Type} [Field K] [Cubic K]

theorem affine (K : Type) [Field K] [Cubic K] : Algebra.FiniteType K (R K) := by
  exact Algebra.FiniteType.trans (S:=Polynomial K) inferInstance inferInstance

theorem finite_sections (A : Rep K) : Module.Finite (R K) (Sections A) := by
  haveI := affine K
  haveI := Algebra.FiniteType.isNoetherianRing K (R K)
  exact finite_H (var K) A

theorem prepend {W B : Rep K} {n : ℕ} {I : Ideal (R K)}
    {L : Type} [AddCommGroup L] [Module (R K) L]
    (e : Sections B ≃ₗ[R K] L) (h : Carries (L × Sections W) n I) :
    Carries (Sections (B.both W)) n I :=
  h.iso ((e.symm.prodCongr (LinearEquiv.refl _ _)).trans
    (parts (family K (R K) (R K)) B W).symm)

theorem add_free {W : Rep K} {n d : ℕ} {I : Ideal (R K)}
    (h : Carries (Sections W) n I) (hd : 2 ≤ d) :
    Carries (Sections ((M K d).both W)) (n+1) I :=
  prepend (samples (L:=R K) (V:=R K) hd) h.free

theorem add_left {W : Rep K} {n : ℕ} {I : Ideal (R K)}
    (h : Carries (Sections W) n I) (k : ℕ) :
    Carries (Sections (copiesWith (left K) W k)) (n+2*k) I := by
  induction k with
  | zero => simpa [copiesWith]
  | succ k ih =>
    rw [copiesWith,show n + 2 * (k+1) = n + 2*k+1+1 by omega]
    exact (add_free (add_free ih (by decide : 2 ≤ 7)) (by decide : 2 ≤ 7)).iso
      (by_iso _ ((M K 7).assoc (M K 7) _).symm).some

theorem add_right {t : Dot K} (hy : t.y ≠ 0) {W : Rep K} {n : ℕ} {I : Ideal (R K)}
    (h : Carries (Sections W) n I) (k : ℕ) :
    Carries (Sections (copiesWith (right t) W k)) (n+2*k) (J t.flip ^ k * I) := by
  induction k with
  | zero => simpa [copiesWith]
  | succ k ih =>
    rw [copiesWith,show n + 2 * (k+1) = n + 2*k+1+1 by omega,pow_succ',mul_assoc]
    have hf := add_free ih (by decide : 2 ≤ 11)
    have ht := prepend (B:=N t 3) (recovered t (by decide : 3 ≤ 3) hy)
      (hf.ideal (nonzero t.flip))
    exact ht.iso (by_iso _ ((N t 3).assoc (M K 11) _).symm).some

theorem ties {t : Dot K} (hs : Endless t) :
    EqualTests (left K) (right t) (var K) := by
  intro V _ _ _ _ _
  exact equal V hs

theorem no_virtual {t : Dot K} (hs : Endless t) {k : ℕ} (hk : 0 < k) :
    ¬ Pre (k • cl (left K)) (k • cl (right t)) := by
  haveI := affine K
  intro h
  obtain ⟨W,⟨e⟩⟩ := balance (var K) k (ties hs) h
  haveI := finite_sections W
  obtain ⟨n,I,hi,hw⟩ := Volume.choose (R K) (Sections W)
  have hn : J t.flip ^ k * I ≠ ⊥ :=
    mul_ne_zero (pow_ne_zero k (nonzero t.flip)) hi
  obtain ⟨a,b,ha,hb,he⟩ := Volume.scale ((add_left hw k).iso e) (add_right hs.nonzero hw k) hn
  classical
  exact hs (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k,hk,obstruction hi ha hb he⟩)

end Elm
