import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Compatible lines and closed walks

An oriented edge carries a two by two matrix over a field. Several matrices
may occur between the same vertices. We allow singular and zero matrices.
Every edge admits a reverse labelled by a nonzero multiple of its adjugate.

Choose a common invariant line for the closed walks at each vertex. A vertex
can receive several nonzero images from one such line, but they are collinear.
A well-order on the vertices gives priority to the earliest origin that sends
a nonzero image. A conflict across an edge would force the two endpoints to
use the same origin, by traversing the edge in both directions.
-/

namespace Transport20
open Matrix Module Submodule

abbrev Plane (K : Type*) := Fin 2 → K
abbrev Mat (K : Type*) := Matrix (Fin 2) (Fin 2) K

variable {K I : Type*} [Field K]

def wedge (x y : Plane K) : K := x 0 * y 1 - x 1 * y 0

theorem wedge_swap (x y : Plane K) : wedge x y = -wedge y x := by
  unfold wedge
  ring

theorem wedge_smul (x y : Plane K) (a : K) : wedge x (a • y) = a * wedge x y := by
  simp only [wedge, Pi.smul_apply, smul_eq_mul]
  ring

/-- This formula also applies when the edge has rank less than two. -/
theorem wedge_adjugate (A : Mat K) (x y : Plane K) :
    wedge (A *ᵥ x) y = wedge x (A.adjugate *ᵥ y) := by
  simp [wedge, adjugate_fin_two, mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem mem_line {x y : Plane K} (hx : x ≠ 0) :
    y ∈ (K ∙ x) ↔ wedge x y = 0 := by
  rw [mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    rw [wedge_smul]
    simp [wedge, mul_comm]
  intro h
  have e := sub_eq_zero.mp h
  by_cases h₀ : x 0 = 0
  · have h₁ : x 1 ≠ 0 := by
      intro h₁
      apply hx
      ext i
      fin_cases i <;> assumption
    rw [h₀, zero_mul] at e
    have hy : y 0 = 0 := (mul_eq_zero.mp e.symm).resolve_left h₁
    refine ⟨y 1 / x 1, ?_⟩
    ext i
    fin_cases i <;> simp [h₀, hy, div_mul_cancel₀ _ h₁]
  refine ⟨y 0 / x 0, ?_⟩
  ext i
  fin_cases i
  · exact div_mul_cancel₀ _ h₀
  change y 0 / x 0 * x 1 = y 1
  rw [div_mul_eq_mul_div, div_eq_iff h₀, mul_comm, ← e, mul_comm]

theorem map_line (A : Mat K) (x y : Plane K) (hy : y ≠ 0) :
    (K ∙ x).map A.mulVecLin ≤ (K ∙ y) ↔ wedge y (A *ᵥ x) = 0 := by
  rw [map_span, Set.image_singleton, span_singleton_le_iff_mem, mulVecLin_apply,
    mem_line hy]

variable {E : I → I → Mat K → Prop} {s i j : I} {A B : Mat K}

def Reversible (E : I → I → Mat K → Prop) : Prop :=
  ∀ i j A, E i j A → ∃ c : K, c ≠ 0 ∧ E j i (c • A.adjugate)

/-- The final index records the ordered product of the edge matrices. -/
inductive Walk (E : I → I → Mat K → Prop) (s : I) : I → Mat K → Prop
  | nil : Walk E s s 1
  | snoc {i j : I} {P A : Mat K} : Walk E s i P → E i j A → Walk E s j (A * P)

/-- Reverse the first walk one edge at a time, appending the reversed
edges to the second walk. The resulting closed walk fixes the seed line. -/
theorem endpoints (rev : Reversible E) {u : Plane K}
    (loop : ∀ P, Walk E s s P → wedge u (P *ᵥ u) = 0)
    (p : Walk E s j A) (q : Walk E s j B) :
    wedge (A *ᵥ u) (B *ᵥ u) = 0 := by
  induction p generalizing B with
  | nil => rw [one_mulVec]; exact loop B q
  | @snoc i j P A p hA ih =>
    obtain ⟨c, hc, hr⟩ := rev i j A hA
    have h := ih (q.snoc hr)
    rw [← mulVec_mulVec, smul_mulVec, wedge_smul] at h
    rw [← mulVec_mulVec, wedge_adjugate]
    exact (mul_eq_zero.mp h).resolve_left hc

/-- A line preserved along the edges is preserved along each walk. -/
theorem along_walk {L : I → Submodule K (Plane K)}
    (compat : ∀ i j A, E i j A → (L i).map A.mulVecLin ≤ L j)
    (p : Walk E s j A) : (L s).map A.mulVecLin ≤ L j := by
  induction p with
  | nil => rw [mulVecLin_one, Submodule.map_id]
  | snoc _ hA ih =>
    rw [mulVecLin_mul, Submodule.map_comp]
    exact (map_mono ih).trans (compat _ _ _ hA)

/-- In a conflict both the forward and the reverse images are nonzero. -/
theorem conflict (rev : Reversible E) (edge : E i j A) {x y : Plane K}
    (bad : wedge y (A *ᵥ x) ≠ 0) :
    A *ᵥ x ≠ 0 ∧ ∃ B, E j i B ∧ B *ᵥ y ≠ 0 := by
  constructor
  · intro hz
    exact bad (by simp [hz, wedge])
  obtain ⟨c, hc, hr⟩ := rev i j A edge
  refine ⟨_, hr, ?_⟩
  intro hz
  rw [smul_mulVec] at hz
  have hz' := (smul_eq_zero.mp hz).resolve_left hc
  apply bad
  rw [wedge_swap, wedge_adjugate, hz']
  simp [wedge]

/-- Every vertex is reached at least from itself, via the empty walk. -/
theorem earliest [LinearOrder I] [WellFoundedLT I] (E : I → I → Mat K → Prop)
    (u : I → Plane K) (hu : ∀ i, u i ≠ 0) (j : I) :
    ∃ s P, Walk E s j P ∧ P *ᵥ u s ≠ 0 ∧
      ∀ t Q, Walk E t j Q → Q *ᵥ u t ≠ 0 → s ≤ t := by
  let S : Set I := {t | ∃ Q, Walk E t j Q ∧ Q *ᵥ u t ≠ 0}
  have hs : S.Nonempty := ⟨j, 1, Walk.nil, by rw [one_mulVec]; exact hu j⟩
  obtain ⟨P, hp, hn⟩ := wellFounded_lt.min_mem S hs
  exact ⟨_, P, hp, hn, fun t Q hq hne =>
    wellFounded_lt.min_le (s := S) (x := t) ⟨Q, hq, hne⟩ hs⟩

/-- Propagate one seed per vertex. The earliest origin takes precedence
whenever two seeds can reach the same vertex with nonzero images. -/
theorem propagate (rev : Reversible E) (u : I → Plane K) (hu : ∀ i, u i ≠ 0)
    (loop : ∀ i P, Walk E i i P → wedge (u i) (P *ᵥ u i) = 0) :
    ∃ L : I → Submodule K (Plane K), (∀ i, finrank K (L i) = 1) ∧
      ∀ i j A, E i j A → (L i).map A.mulVecLin ≤ L j := by
  obtain ⟨ord, wf⟩ := exists_wellOrder I
  choose s P hp hn hm using earliest E u hu
  refine ⟨fun i => K ∙ (P i *ᵥ u (s i)), fun i => finrank_span_singleton (hn i), ?_⟩
  intro i j A edge
  apply (map_line _ _ _ (hn j)).mpr
  by_contra bad
  obtain ⟨ha, B, hr, hb⟩ := conflict rev edge bad
  have eq : s i = s j := le_antisymm
    (hm i _ _ ((hp j).snoc hr) (by rw [← mulVec_mulVec]; exact hb))
    (hm j _ _ ((hp i).snoc edge) (by rw [← mulVec_mulVec]; exact ha))
  have hi := hp i
  rw [eq] at hi bad
  apply bad
  rw [mulVec_mulVec]
  exact endpoints rev (loop (s j)) (hp j) (hi.snoc edge)

/-- Compatible one-dimensional subspaces exist exactly when, separately
at each vertex, all closed walks preserve a common one-dimensional subspace. -/
theorem compatible_iff (rev : Reversible E) :
    (∃ L : I → Submodule K (Plane K), (∀ i, finrank K (L i) = 1) ∧
      ∀ i j A, E i j A → (L i).map A.mulVecLin ≤ L j) ↔
    (∀ i, ∃ U : Submodule K (Plane K), finrank K U = 1 ∧
      ∀ P, Walk E i i P → U.map P.mulVecLin ≤ U) := by
  constructor
  · rintro ⟨L, hL, compat⟩ i
    exact ⟨L i, hL i, fun _ p => along_walk compat p⟩
  intro h
  have seeds : ∀ i, ∃ u : Plane K, u ≠ 0 ∧
      ∀ P, Walk E i i P → wedge u (P *ᵥ u) = 0 := by
    intro i
    obtain ⟨U, hd, hU⟩ := h i
    obtain ⟨v, hv, _⟩ := finrank_eq_one_iff'.mp hd
    have hn : (v : Plane K) ≠ 0 := fun hz => hv (Subtype.ext hz)
    have eq : (K ∙ (v : Plane K)) = U :=
      eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr v.property)
        ((finrank_span_singleton hn).trans hd.symm)
    refine ⟨v, hn, fun P p => (map_line _ _ _ hn).mp ?_⟩
    rw [eq]
    exact hU P p
  choose u hu loop using seeds
  exact propagate rev u hu loop

end Transport20
