import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

/-!
An additive obstruction to gluing.  The statement is about abelian groups.
It is also the pointwise calculation in the proof for finite group schemes.
In that application lifts exist locally, so the paper makes the descent
argument separately.  Nothing here postulates a splitting of group schemes.
-/

namespace Matching15

variable {M B D A I : Type*} [AddCommGroup M] [AddCommGroup B]
  [AddCommGroup D] [AddCommGroup A] {Q : I → Type*} [∀ i, AddCommGroup (Q i)]

/-- A sum of functions of individual coordinates has no mixed difference
on translations with disjoint supports. -/
theorem disjoint [Fintype I] (q : ∀ i, M →+ Q i)
    (g : ∀ i, Q i → A) (x u v : M) (hd : ∀ i, q i u = 0 ∨ q i v = 0) :
    (∑ i, g i (q i (x + u + v))) + (∑ i, g i (q i x)) =
    (∑ i, g i (q i (x + u))) + (∑ i, g i (q i (x + v))) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hd i with e | e <;> simp [e, add_comm]

/-- d records the discrepancy, b the common image. Each discrepancy can
be represented in any single coordinate. The joint kernel is generated
by compatible tuples missing at least one coordinate. -/
structure Data (q : ∀ i, M →+ Q i) (d : M →+ D) (b : M →+ B) : Prop where
  base : ∀ t, ∃ x, d x = 0 ∧ b x = t
  fill : ∀ i : I, ∀ a, ∃ u, d u = a ∧ b u = 0 ∧ ∀ j, j ≠ i → q j u = 0
  cover : ∀ x, d x = 0 → b x = 0 →
    x ∈ AddSubgroup.closure {z | d z = 0 ∧ ∃ i, q i z = 0}

variable {q : ∀ i, M →+ Q i} {d : M →+ D} {b : M →+ B}
  (H : Data q d b) (f : M → A)
  (vanish : ∀ x, d x = 0 → f x = 0)
  (mixed : ∀ x u v, (∀ i, q i u = 0 ∨ q i v = 0) →
    f (x + u + v) + f x = f (x + u) + f (x + v))

include H vanish mixed

theorem translate (v : M) (hv : d v = 0) (hb : b v = 0) :
    ∀ x, f (x + v) = f x := by
  have mem := H.cover v hv hb
  clear hv hb
  induction mem using AddSubgroup.closure_induction with
  | mem v h =>
    obtain ⟨vd, i, vi⟩ := h
    intro x
    obtain ⟨u, du, _, only⟩ := H.fill i (d x)
    have eq := mixed (x-u) u v (fun j => by
      by_cases e : j = i
      · exact Or.inr (e.symm ▸ vi)
      · exact Or.inl (only j e))
    rw [sub_add_cancel, vanish (x-u) (by simp [du]),
      vanish (x-u+v) (by simp [du, vd]), add_zero, add_zero] at eq
    exact eq
  | zero => simp
  | add a b _ _ ha hb =>
    intro x
    rw [← add_assoc, hb, ha]
  | neg a _ ha =>
    intro x
    exact (by simpa using (ha (x + -a)).symm)

theorem factor [Nontrivial I] :
    ∃! φ : B → D →+ A, ∀ x, f x = φ (b x) (d x) := by
  obtain ⟨i, j, ij⟩ := exists_pair_ne I
  have same : ∀ x y, d x = d y → b x = b y → f x = f y := by
    intro x y hd hb
    have e := translate H f vanish mixed (x-y) (by simp [hd]) (by simp [hb]) y
    rwa [add_sub_cancel] at e
  have onto : ∀ t a, ∃ x, b x = t ∧ d x = a := by
    intro t a
    obtain ⟨z, dz, bz⟩ := H.base t
    obtain ⟨u, du, bu, _⟩ := H.fill i a
    exact ⟨z+u, by simp [bu, bz], by simp [du,dz]⟩
  choose s bs ds using onto
  let φ (t : B) : D →+ A := {
    toFun := fun a => f (s t a)
    map_zero' := vanish _ (ds t 0)
    map_add' := by
      intro a a'
      obtain ⟨u, du, bu, hu⟩ := H.fill i a
      obtain ⟨v, dv, bv, hv⟩ := H.fill j a'
      obtain ⟨z, dz, bz⟩ := H.base t
      have e := mixed z u v (fun k => by
        by_cases h : k = i
        · exact Or.inr (hv k (h ▸ ij))
        · exact Or.inl (hu k h))
      rw [vanish z dz, add_zero] at e
      rw [same (s t (a+a')) (z+u+v) (by simp [ds,dz,du,dv]) (by simp [bs,bz,bu,bv]),
        same (s t a) (z+u) (by simp [ds,dz,du]) (by simp [bs,bz,bu]),
        same (s t a') (z+v) (by simp [ds,dz,dv]) (by simp [bs,bz,bv])]
      exact e }
  refine ⟨φ, fun x => same x _ (ds _ _).symm (bs _ _).symm, ?_⟩
  intro ψ h
  funext t
  apply AddMonoidHom.ext
  intro a
  change ψ t a = f (s t a)
  simpa only [ds,bs] using (h (s t a)).symm

end Matching15
