import Arithmetic.Arrangements.Curves.ElmShortOrder
import Arithmetic.Arrangements.Curves.ElmEquality

/-! The opposite-point extension and the two-sign dimension bound
give the reverse inequality on probes over the curve. -/
noncomputable section
namespace Elm.Shorter
open Orbit Module
variable {K : Type} [Field K] [Cubic K]

def squeeze (p : Dot K) (hy : p.y ≠ 0) :
    Extn (N p 4) ((M K 6).both (M K 6)) (N p.flip 8) :=
  exactSequence (L:=twist p 4) (P:=free K 6) (Q:=free K 6) (H:=twist p.flip 8)
    (opposite p hy 4) (opposite p hy 7)
    (by simp only [free,twist,dim_pointed]; rw [dim_plain _ (by decide)])
    (by simp only [free,twist,dim_pointed]; rw [dim_plain _ (by decide)])

def Orders (t : Dot K) : Prop := ∀ X, h (A t) X ≤ h (B K) X

theorem tie (V : Type) [AddCommGroup V] [Module K V]
    [Module (R K) V] [IsScalarTower K (R K) V] [Module.Finite K V]
    {t : Dot K} (hy : t.y ≠ 0) (o : Orders t) (r : Orders t.flip) :
    h (A t) (test K V) = h (B K) (test K V) := by
  have ht := o (test K V)
  have hu := r (test K V)
  have h₁ := h_bound (squeeze t hy) (test K V)
  have h₂ := h_bound (squeeze t.flip (by simpa using hy)) (test K V)
  have h₃ := bounded t (by decide : 3 ≤ 8) V hy
  have h₂' := h_free (K:=K) (V:=V) (by decide : 2 ≤ 2)
  have h₄ := h_free (K:=K) (V:=V) (by decide : 2 ≤ 4)
  have h₆ := h_free (K:=K) (V:=V) (by decide : 2 ≤ 6)
  simp only [A,B,h_both,h₂',h₄,h₆,flip_flip] at ht hu h₁ h₂ ⊢
  omega

end Elm.Shorter
