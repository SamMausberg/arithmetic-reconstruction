import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace Cubic

variable {k : Type*} [Field k]

/- On a joint eigenspace, interchange the two linear inputs. -/
theorem oneLine {V : Type*} [AddCommGroup V] [Module k V]
    (T : V → V → V → V) (l : V → V → k) (x z : V)
    (symm : ∀ a b c, T a b c = T b a c)
    (eigen : ∀ a b c, T a b c = (l a c) • b)
    (hx : l x z ≠ 0) (y : V) :
    y = ((l x z)⁻¹ * l y z) • x := by
  have h : (l x z) • y = (l y z) • x := by
    rw [← eigen, symm, eigen]
  rw [mul_smul, ← h, ← mul_smul, inv_mul_cancel₀ hx, one_smul]

/- In coordinate lines, the invariant trace fixes the cubic. The last slot
   denotes the conjugate input, allowed to vary independently. -/
theorem diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : (ι → k) → (ι → k) → ι → k) (c : k)
    (symm : ∀ x y z i, d x z i * y i = d y z i * x i)
    (traceD : ∀ x z, ∑ i, d x z i = c * ∑ i, x i * z i)
    (x y z : ι → k) (i : ι) :
    d x z i * y i = c * x i * y i * z i := by
  let e : ι → k := fun j => if i = j then 1 else 0
  have outside (j : ι) (h : j ≠ i) : d e z j = 0 := by
    simpa [e, Ne.symm h] using symm e (fun _ => 1) z j
  have ht := traceD e z
  rw [Finset.sum_eq_single i (fun j _ h => outside j h) (by simp)] at ht
  rw [Finset.sum_eq_single i (fun j _ h => by simp [e, Ne.symm h]) (by simp)] at ht
  have hi : d e z i = c * z i := by simpa [e] using ht
  have hc := symm x e z i
  rw [hi, show e i = 1 by simp [e], mul_one] at hc
  rw [hc]
  ring

/- The off-diagonal entry of a perturbation is a constant multiple of
   the corresponding eigenvalue difference. -/
theorem tangent {X : Type*} (gap q : X → k)
    (comm : ∀ x y, gap x * q y = gap y * q x)
    (x : X) (h : gap x ≠ 0) :
    ∃ c : k, ∀ y, q y = c * gap y := by
  refine ⟨(gap x)⁻¹ * q x, fun y => ?_⟩
  apply mul_left_cancel₀ h
  rw [comm x y]
  calc
    _ = (gap x * (gap x)⁻¹) * (gap y * q x) := by rw [mul_inv_cancel₀ h, one_mul]
    _ = _ := by ring

end Cubic
