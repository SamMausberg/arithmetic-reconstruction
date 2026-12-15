import Arithmetic.Bases.FinalRow.RotaFieldVerify
import Arithmetic.Bases.FinalRow.RotaFieldForms
import Arithmetic.Bases.FinalRow.RotaFieldTwo
import Arithmetic.Bases.FinalRow.RotaFieldBridge

/-!
# Rota's basis conjecture with two projectively equal bases at rank five

Over an arbitrary field, four bases U, V, X, Y with U and V equal up to
scalings and permutation have a single arrangement that works with every
fifth basis Z. The five hyperplane normals are linearly independent.
-/
open Matrix
open scoped Classical

noncomputable section
namespace Rota.Field5

variable {K : Type*} [Field K] {U V X Y Z : Mat K}

namespace Expansion

def first : Perm := Equiv.ofBijective baseP
  ((show Function.Injective baseP by decide +kernel).bijective_of_nat_card_le (le_refl _))
def second : Perm := Equiv.ofBijective splitQ
  ((show Function.Injective splitQ by decide +kernel).bijective_of_nat_card_le (le_refl _))
def third : Perm := Equiv.ofBijective cyclicQ
  ((show Function.Injective cyclicQ by decide +kernel).bijective_of_nat_card_le (le_refl _))

theorem split_failure (hx : X.det ≠ 0) (hy : Y.det ≠ 0)
    (hn : ¬ Prefix 1 1 X Y) (a b : Idx) (r : Perm) :
    sForm (((Frame.ofMatrix X hx).proj a).submatrix r r)
      (((Frame.ofMatrix Y hy).proj b).submatrix r r) = 0 := by
  rw [← split_form]
  exact form_zero hx hy hn first second 0 a 2 b r

theorem cyclic_failure (hx : X.det ≠ 0) (hy : Y.det ≠ 0)
    (hn : ¬ Prefix 1 1 X Y) (a b : Idx) (r : Perm) :
    tForm (((Frame.ofMatrix X hx).proj a).submatrix r r)
      (((Frame.ofMatrix Y hy).proj b).submatrix r r) = 0 := by
  rw [← cyclic_form]
  exact form_zero hx hy hn first third 2 a 3 b r

theorem reduce_failure (hx : X.det ≠ 0) (hy : Y.det ≠ 0)
    (hn : ¬ Prefix 1 1 X Y) :
    Reduced (Frame.ofMatrix X hx) (Frame.ofMatrix Y hy) := by
  have hs := split_failure hx hy hn
  by_cases h2 : (2 : K) = 0
  · exact Two.reduce_twisted h2 (fun a b ↦ mixed_rect (hs a b) h2)
  have h (a b : Idx) := mixed_vanish (hs a b) (cyclic_failure hx hy hn a b) h2
  exact Frame.reduce_mixed (fun a b ↦ (h a b).1) (fun a b ↦ (h a b).2)

end Expansion

theorem axes_dense_prefix (hx : X.det ≠ 0) (hy : Y.det ≠ 0)
    (hc : (Frame.ofMatrix X hx).Coordinate) (hd : (Frame.ofMatrix Y hy).Dense) :
    Prefix 1 1 X Y := by
  obtain ⟨p, hp⟩ := hc
  exact axes_prefix hx hy (fun a ↦ ⟨p a, hp a⟩) (fun i j ↦ hd j i)

theorem universal_prefix (hx : X.det ≠ 0) (hy : Y.det ≠ 0) : Prefix 1 1 X Y := by
  by_contra hn
  rcases Expansion.reduce_failure hx hy hn with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · exact hn (axes_dense_prefix hx hy hc hd)
  exact hn (axes_dense_prefix hy hx hc hd).swap

theorem universal_repeated_prefix
    (hu : U.det ≠ 0) (hv : V.det ≠ 0) (hx : X.det ≠ 0) (hy : Y.det ≠ 0)
    (hp : ∀ a, ∃ (b : Idx) (c : K), c ≠ 0 ∧ column V a = c • column U b) :
    Prefix U V X Y :=
  repeated_prefix (fun _ _ ↦ universal_prefix) hu hv hx hy hp

theorem three_exceptional
    (hu : U.det ≠ 0) (hv : V.det ≠ 0) (hx : X.det ≠ 0) (hy : Y.det ≠ 0) (hz : Z.det ≠ 0)
    (hp : ∀ a, ∃ (b : Idx) (c : K), c ≠ 0 ∧ column V a = c • column U b) :
    Arranged U V X Y Z :=
  (universal_repeated_prefix hu hv hx hy hp).complete hz

theorem repeated
    (hu : U.det ≠ 0) (hx : X.det ≠ 0) (hy : Y.det ≠ 0) (hz : Z.det ≠ 0) :
    Arranged U U X Y Z :=
  three_exceptional hu hu hx hy hz (fun a ↦ ⟨a, 1, one_ne_zero, (one_smul _ _).symm⟩)

end Rota.Field5
