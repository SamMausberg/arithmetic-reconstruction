import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Ring

/-!
Two local arguments in the construction with induced matchings.
The first identifies the obstruction to a mixed tuple, in any number
of parts. The second proves uniqueness of the cover for a given request.
-/

namespace InducedReader

section Geometry

variable {I : Type*} [Fintype I]

def dot (x y : I → ℤ) : ℤ := ∑ i, x i * y i
def distSq (x y : I → ℤ) : ℤ := ∑ i, (x i - y i)^2

/-- Inner products with both translation vectors agree within a class. -/
theorem mixed_identity (x y u v : I → ℤ)
    (hu : dot x u = dot y u) (hv : dot x v = dot y v) :
    distSq (fun i => x i + u i) (fun i => y i + v i) =
      distSq u v + distSq x y := by
  have step (i : I) :
      (x i + u i - (y i + v i))^2 =
      (u i - v i)^2 + (x i - y i)^2 +
        2 * ((x i * u i - y i * u i) - (x i * v i - y i * v i)) := by ring
  unfold distSq
  unfold dot at hu hv
  simp only [step, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    hu, hv, sub_self, mul_zero, add_zero]

/-- The distance window excludes a pair of endpoints from distinct entries. -/
theorem mixed_excluded (x y u v : I → ℤ) (mean width : ℤ)
    (hu : dot x u = dot y u) (hv : dot x v = dot y v)
    (band : mean - width ≤ distSq u v)
    (separation : 2 * width < distSq x y) :
    mean + width < distSq (fun i => x i + u i) (fun i => y i + v i) := by
  rw [mixed_identity _ _ _ _ hu hv]
  omega

end Geometry

/-- The six adjacent pairs of a cycle. Even pairs take the original
endpoints. Odd pairs take the ports. Covering each cycle vertex once
forces the three original endpoints to be used or all three ports. -/
theorem cycle (a b c d e f : Bool) :
    a.toNat + b.toNat = 1 ∧ b.toNat + c.toNat = 1 ∧ c.toNat + d.toNat = 1 ∧
    d.toNat + e.toNat = 1 ∧ e.toNat + f.toNat = 1 ∧ f.toNat + a.toNat = 1 ↔
    b = !a ∧ c = a ∧ d = !a ∧ e = a ∧ f = !a := by
  decide +revert

section Reader

variable {A X Y Z : Type*}
variable (x : A → X) (y : A → Y) (z : A → Z)
variable (E : X → Y → Z → Prop) (request : A → Prop)

/-- The first projection indexes entries. A cover pairs the requested first
vertices with requested second and third vertices, each used once. -/
def covers (p q : Equiv.Perm {i // request i}) : Prop :=
  ∀ i : {i // request i}, E (x i.val) (y (p i).val) (z (q i).val)

/-- Under inducedness, a cover must pair equal indices, and it exists
exactly if every requested diagonal entry is available. -/
theorem read_iff
    (induced : ∀ i j k, E (x i) (y j) (z k) → i = j ∧ i = k)
    (p q : Equiv.Perm {i // request i}) :
    covers x y z E request p q ↔
      p = Equiv.refl _ ∧ q = Equiv.refl _ ∧ ∀ i, request i → E (x i) (y i) (z i) := by
  constructor
  · intro h
    have hp : p = Equiv.refl _ :=
      Equiv.ext (fun i => Subtype.ext (induced _ _ _ (h i)).1.symm)
    have hq : q = Equiv.refl _ :=
      Equiv.ext (fun i => Subtype.ext (induced _ _ _ (h i)).2.symm)
    refine ⟨hp, hq, ?_⟩
    subst p q
    exact fun i hi => h ⟨i, hi⟩
  · rintro ⟨rfl, rfl, h⟩ i
    exact h i.val i.property

end Reader


section Counts

variable {A X Y Z L W : Type*}
variable (x : L → A → X) (y : L → A → Y) (z : L → A → Z)
variable (E : Fin 3 → X → Y → Z → Prop) (V : W → A → Prop)

abbrev Bijections (V : W → A → Prop) (w : W) :=
  Fin 3 → Equiv.Perm {i // V w i}

/-- One address, one witness and two bijections for each of the three
copies. In the shifted copies the coordinates have been shifted back. -/
abbrev Records :=
  Σ a : L, Σ w : W, {pq : Bijections V w × Bijections V w //
    ∀ k, covers (x a) (y a) (z a) (E k) (V w) (pq.1 k) (pq.2 k)}

def approved (a : L) (w : W) : Prop :=
  ∀ i, V w i → E 0 (x a i) (y a i) (z a i)

variable (induced : ∀ a k i j l,
  E k (x a i) (y a j) (z a l) → i = j ∧ i = l)
variable (dummy : ∀ a k, k ≠ 0 → ∀ i, E k (x a i) (y a i) (z a i))

/-- Exact counting after release of the requested endpoints, including
the empty request. With an induced mask the two dummy copies have
exactly one completion. -/
def recordsEquiv (induced : ∀ a k i j l,
    E k (x a i) (y a j) (z a l) → i = j ∧ i = l)
    (dummy : ∀ a k, k ≠ 0 → ∀ i, E k (x a i) (y a i) (z a i)) :
    Records x y z E V ≃ Σ a : L, {w : W // approved x y z E V a w} where
  toFun r := ⟨r.1, r.2.1,
    ((read_iff _ _ _ _ _ (induced r.1 0) _ _).mp (r.2.2.property 0)).2.2⟩
  invFun r := ⟨r.1, r.2.val, ⟨(fun _ => Equiv.refl _, fun _ => Equiv.refl _), by
    intro k i
    by_cases h : k = 0
    · subst k
      exact r.2.property i.val i.property
    · exact dummy r.1 k h i.val⟩⟩
  left_inv := by
    rintro ⟨a, w, ⟨⟨p, q⟩, h⟩⟩
    have hp : p = fun _ => Equiv.refl _ := funext fun k =>
      ((read_iff _ _ _ _ _ (induced a k) _ _).mp (h k)).1
    have hq : q = fun _ => Equiv.refl _ := funext fun k =>
      ((read_iff _ _ _ _ _ (induced a k) _ _).mp (h k)).2.1
    subst p q
    rfl
  right_inv := by rintro ⟨a, w, h⟩; rfl

open scoped Classical

set_option synthInstance.maxSize 512 in
include induced dummy in
theorem record_count [Fintype L] [Fintype W] [Fintype A] :
    Fintype.card (Records x y z E V) =
    ∑ a : L, Fintype.card {w : W // approved x y z E V a w} := by
  rw [Fintype.card_congr (recordsEquiv x y z E V induced dummy), Fintype.card_sigma]

end Counts


end InducedReader
