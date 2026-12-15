import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Monotone.Basic

/-!
Two local criteria for the circuit arguments. All score thresholds may be
scaled by a common positive denominator. Only rejections need an upper
bound on the counter. The second criterion works over every abelian group.
-/

namespace Ordered15

/-- A bounded counter. It may saturate even if its unbounded version
is much larger on positive inputs. -/
def clipped (h δ A : ℕ) := min (h - 1) (A / δ)

theorem clipped_cut {A B a b h j f : ℕ} (hab : b < a) (hj : j < h)
    (hf : f ≤ 1)
    (hn : f = 0 → B ≤ A + b ∧ A < h * (a - b))
    (hp : f = 1 → A + a ≤ B) :
    j < clipped h (a - b) A + f ↔
      (j + 1) * (a - b) ≤ A ∨ (j * (a - b) ≤ A ∧ j * (a - b) + a ≤ B) := by
  have hd : 0 < a - b := by omega
  have lo := Nat.le_div_iff_mul_le hd (x := j) (y := A)
  have hi := Nat.le_div_iff_mul_le hd (x := j+1) (y := A)
  have top := Nat.le_div_iff_mul_le hd (x := h) (y := A)
  unfold clipped
  rw [Nat.add_mul, one_mul] at hi ⊢
  by_cases e : f = 0
  · obtain ⟨h₁,h₂⟩ := hn e
    omega
  · have := hp (by omega)
    omega

/-- Positive cuts of the counter and counter plus answer, with only
one threshold on B per cut. No nesting assumption on summands. -/
theorem simultaneous {X : Type*} [Preorder X] (A B f : X → ℕ)
    (ma : Monotone A) (mb : Monotone B) {a b h : ℕ}
    (hab : b < a) (hh : 0 < h) (hf : ∀ x, f x ≤ 1)
    (hn : ∀ x, f x = 0 → B x ≤ A x + b ∧ A x < h * (a - b))
    (hp : ∀ x, f x = 1 → A x + a ≤ B x) :
    ∃ w : X → ℕ, (∀ x, w x < h) ∧ Monotone w ∧
      Monotone (fun x => w x + f x) ∧
      (∀ x j, j < w x ↔ j + 1 < h ∧ (j + 1) * (a - b) ≤ A x) ∧
      (∀ x j, j < h → (j < w x + f x ↔
        (j + 1) * (a - b) ≤ A x ∨
        (j * (a - b) ≤ A x ∧ j * (a - b) + a ≤ B x))) := by
  let w := fun x => clipped h (a - b) (A x)
  have bound (x : X) : w x < h := by unfold w clipped; omega
  have cuts (x : X) (j : ℕ) (hj : j < h) :=
    clipped_cut hab hj (hf x) (hn x) (hp x)
  refine ⟨w, bound, ?_, ?_, ?_, cuts⟩
  · intro x y hxy
    exact min_le_min le_rfl (Nat.div_le_div_right (ma hxy))
  · intro x y hxy
    change w x + f x ≤ w y + f y
    by_contra hlt
    let j := w y + f y
    have hj : j < h := by
      have := bound x
      have := hf x
      unfold j
      omega
    have hx := (cuts x j hj).mp (show j < w x + f x from Nat.lt_of_not_le hlt)
    have hy : j < w y + f y := (cuts y j hj).mpr
      (hx.imp (fun e => e.trans (ma hxy))
        (fun e => ⟨e.1.trans (ma hxy),e.2.trans (mb hxy)⟩))
    exact (Nat.lt_irrefl j) hy
  · intro x j
    have hd : 0 < a - b := by omega
    have cut := Nat.le_div_iff_mul_le hd (x := j + 1) (y := A x)
    unfold w clipped
    omega

section Sparse
open Finset
variable {I V M : Type*} [DecidableEq I] [DecidableEq V] [AddCommGroup M]

/-- Every nonempty subfamily within S has a position used by only one
member of that subfamily. -/
def UniqueIndex (A : I → Finset V) (S : Finset I) : Prop :=
  ∀ T ⊆ S, T.Nonempty → ∃ i ∈ T, ∃ v ∈ A i, ∀ j ∈ T, j ≠ i → v ∉ A j

/-- Prescribed symbols can be attained simultaneously. -/
theorem prescribe (A : I → Finset V) (z : I → M) (S : Finset I)
    (hu : UniqueIndex A S) :
    ∃ y : V → M, ∀ i ∈ S, ∑ v ∈ A i, y v = z i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases e : S.Nonempty
    · obtain ⟨i,hi,v,hv,priv⟩ := hu S Subset.rfl e
      obtain ⟨y,hy⟩ := ih (S.erase i) (erase_ssubset hi)
        (fun T hT => hu T (hT.trans (erase_subset i S)))
      let c := z i - ∑ w ∈ A i, y w
      refine ⟨fun w => y w + if w = v then c else 0, ?_⟩
      intro j hj
      rw [sum_add_distrib]
      by_cases ji : j = i
      · subst j
        have e : (∑ w ∈ A i, if w = v then c else 0) = c := by
          rw [sum_eq_single_of_mem v hv (fun w _ h => if_neg h)]
          simp
        rw [e]
        simp [c]
      · have h := priv j hj ji
        have e : (∑ w ∈ A j, if w = v then c else 0) = 0 := by
          exact sum_eq_zero (fun w hw => if_neg (fun (he : w = v) => h (he ▸ hw)))
        rw [e, add_zero, hy j (mem_erase.mpr ⟨ji,hj⟩)]
    · exact ⟨fun _ => 0, fun i hi => (e ⟨i,hi⟩).elim⟩

/-- All fibres of the linear observation on S have equal size by
translation. This also gives uniform symbols under uniform sampling. -/
def Fibre (A : I → Finset V) (S : Finset I) (z : I → M) :=
  {y : V → M // ∀ i ∈ S, ∑ v ∈ A i, y v = z i}

theorem equipotent (A : I → Finset V) (S : Finset I) (hu : UniqueIndex A S)
    (z z' : I → M) : Nonempty (Fibre A S z ≃ Fibre A S z') := by
  obtain ⟨u,hu'⟩ := prescribe A (fun i => z' i - z i) S hu
  refine ⟨{
    toFun := fun y => ⟨fun v => y.val v + u v, ?_⟩
    invFun := fun y => ⟨fun v => y.val v - u v, ?_⟩
    left_inv := fun y => Subtype.ext (funext fun _ => add_sub_cancel_right _ _)
    right_inv := fun y => Subtype.ext (funext fun _ => sub_add_cancel _ _)
  }⟩
  · intro i hi
    rw [sum_add_distrib, hu' i hi, y.property i hi]
    simp
  · intro i hi
    rw [sum_sub_distrib, hu' i hi, y.property i hi]
    simp
end Sparse

end Ordered15
