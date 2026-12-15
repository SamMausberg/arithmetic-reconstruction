import Arithmetic.Bases.Triangles.RotaTriangleResidualDef
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Indexing the signed filling of a sparse remainder
An index i marks a directed AB edge. Pairings at the vertices give walks
a i, b i, c i, a (σ i) where σ = u ∘ v is a product of two involutions.
-/
noncomputable section
open scoped Classical
namespace Rota.Triangle.Strip

def unit (P : Prop) : ℕ := if P then 1 else 0

structure Walk (Γ I : Type*) where
  a : I → Γ
  b : I → Γ
  c : I → Γ
  u : Equiv.Perm I
  v : Equiv.Perm I
  fu : Function.Involutive u
  fv : Function.Involutive v
  fixed : ∀ i, u (v i) = i → u i = i

namespace Walk
variable {Γ I : Type*}
def next (W : Walk Γ I) := W.v.trans W.u
@[simp] lemma next_apply (W : Walk Γ I) (i : I) : W.next i = W.u (W.v i) := rfl
end Walk

structure Indexing {Γ I : Type*} [Fintype I] (W : Walk Γ I)
    (R : Graph Γ Γ Γ) (K : ℕ) : Prop where
  da : ∀ x, {i | W.a (W.next i) = x}.ncard ≤ K
  db : ∀ x, {i | W.b i = x}.ncard ≤ K
  dc : ∀ x, {i | W.c i = x}.ncard ≤ K
  ab : ∀ x y, (∑ i, unit (W.a i = x ∧ W.b i = y)) = unit (R.ab x y)
  bc : ∀ y z, (∑ i, unit (W.b i = y ∧ W.c i = z)) = unit (R.bc y z)
  ca : ∀ z x, (∑ i, unit (W.c i = z ∧ W.a (W.next i) = x)) = unit (R.ca z x)

def IndexAssertion (Γ : Type) [Fintype Γ] : Prop :=
  ∀ (R : Graph Γ Γ Γ) (K : ℕ), R.Balanced → (∀ x, R.da x ≤ K) →
    (∀ y, R.db y ≤ K) → (∀ z, R.dc z ≤ K) →
    ∃ (I : Type) (_ : Fintype I) (W : Walk Γ I),
      Nat.card I = {p : Γ × Γ | R.ab p.1 p.2}.ncard ∧ Indexing W R K

end Rota.Triangle.Strip
