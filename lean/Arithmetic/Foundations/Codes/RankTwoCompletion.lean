import Arithmetic.Foundations.Codes.RankTwoGates
import Mathlib.Algebra.Field.ZMod

/-!
# Binary scalar products and ordinary rank-two completion

A partial matrix has one optional entry at each position. A blank has no
constraints. The first two rows and columns contain the identity pivot and
the prescribed coordinates of the row and column vectors. The other given
entries specify scalar products.
-/

namespace RankTwoCompletion

open Matrix

variable {K R C : Type} [Field K]

abbrev Vec (K : Type) := K × K

def dot (u v : Vec K) : K := u.1 * v.1 + u.2 * v.2

/-- A specified scalar or a blank. -/
def fits (p : Option K) (x : K) : Prop := ∀ t, p = some t → x = t

omit [Field K] in
@[simp] theorem fits_none (x : K) : fits none x := by simp [fits]
omit [Field K] in
@[simp] theorem fits_some (x t : K) : fits (some t) x ↔ x = t := by simp [fits]

def agrees (p : Vec (Option K)) (x : Vec K) : Prop := fits p.1 x.1 ∧ fits p.2 x.2

/-- The definition does not identify entries in two different blank positions. -/
def Completable [Fintype C] (P : Matrix R C (Option K)) : Prop :=
  ∃ A : Matrix R C K, A.rank ≤ 2 ∧ ∀ i j, fits (P i j) (A i j)

def coord {α : Type} (v : Vec α) (i : Fin 2) : α := if i = 0 then v.1 else v.2

/-- The specified entries of the actual partial matrix. -/
def partialMatrix (U : R → Vec (Option K)) (V : C → Vec (Option K))
    (T : R → C → Option K) : Matrix (Fin 2 ⊕ R) (Fin 2 ⊕ C) (Option K) :=
  fromBlocks ((1 : Matrix (Fin 2) (Fin 2) K).map some)
    (Matrix.of fun i j => coord (V j) i)
    (Matrix.of fun i j => coord (U i) j)
    (Matrix.of T)

variable [Fintype R] [Fintype C]

/-- Exactness of the identity-pivot construction with arbitrary coordinate
pins and scalar-product tests. -/
theorem dot_tests_iff (U : R → Vec (Option K)) (V : C → Vec (Option K))
    (T : R → C → Option K) :
    Completable (partialMatrix U V T) ↔
    ∃ (u : R → Vec K) (v : C → Vec K),
      (∀ i, agrees (U i) (u i)) ∧ (∀ j, agrees (V j) (v j)) ∧
      ∀ i j, fits (T i j) (dot (u i) (v j)) := by
  constructor
  · rintro ⟨A, hr, ha⟩
    let B := A.submatrix Sum.inl Sum.inr
    let G := A.submatrix Sum.inr Sum.inl
    let D := A.submatrix Sum.inr Sum.inr
    have he : fromBlocks (1 : Matrix (Fin 2) (Fin 2) K) B G D = A := by
      ext (i | i) (j | j)
      · exact ((fits_some _ _).mp (ha (.inl i) (.inl j))).symm
      · rfl
      · rfl
      · rfl
    have hd := (RankTwoGates.pivot B G D).mp (he.symm ▸ hr)
    refine ⟨fun i => (G i 0, G i 1), fun j => (B 0 j, B 1 j), ?_, ?_, ?_⟩
    · exact fun i => ⟨ha (.inr i) (.inl 0), ha (.inr i) (.inl 1)⟩
    · exact fun j => ⟨ha (.inl 0) (.inr j), ha (.inl 1) (.inr j)⟩
    · intro i j
      have ht : fits (T i j) (D i j) := ha (.inr i) (.inr j)
      rw [hd, Matrix.mul_apply, Fin.sum_univ_two] at ht
      exact ht
  · rintro ⟨u, v, hu, hv, ht⟩
    let B := Matrix.of fun i j => coord (v j) i
    let G := Matrix.of fun i j => coord (u i) j
    refine ⟨_, (RankTwoGates.pivot B G (G * B)).mpr rfl, ?_⟩
    rintro (i | i) (j | j)
    · exact (fits_some _ _).mpr rfl
    · fin_cases i
      · exact (hv j).1
      · exact (hv j).2
    · fin_cases j
      · exact (hu i).1
      · exact (hu i).2
    · change fits (T i j) ((G * B) i j)
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      exact ht i j

def binary (x : Option K) : Prop := ∀ k, x = some k → k = 0 ∨ k = 1

@[simp] theorem blank : binary (none : Option K) := by simp [binary]
@[simp] theorem zero_bit : binary (some (0 : K)) := by simp [binary]
@[simp] theorem one_bit : binary (some (1 : K)) := by simp [binary]

def binaryPair (v : Vec (Option K)) : Prop := binary v.1 ∧ binary v.2

omit [Fintype R] [Fintype C] in
theorem binary_entries (U : R → Vec (Option K)) (V : C → Vec (Option K))
    (T : R → C → Option K) (hu : ∀ i, binaryPair (U i)) (hv : ∀ j, binaryPair (V j))
    (ht : ∀ i j, binary (T i j)) :
    ∀ i j, binary (partialMatrix U V T i j) := by
  rintro (i | i) (j | j)
  · simp only [partialMatrix, fromBlocks_apply₁₁, Matrix.map_apply, Matrix.one_apply]
    split <;> simp
  · fin_cases i
    · exact (hv j).1
    · exact (hv j).2
  · fin_cases j
    · exact (hu i).1
    · exact (hu i).2
  · exact ht i j

section FiniteTests

open scoped Classical

/-- The zero and one tests are finite sets of positions. -/
noncomputable def tests (K : Type) [Field K] (Z O : Finset (R × C)) (i : R) (j : C) :
    Option K :=
  if (i, j) ∈ Z then some 0 else if (i, j) ∈ O then some 1 else none

omit [Fintype R] [Fintype C] in
theorem tests_binary (Z O : Finset (R × C)) (i : R) (j : C) :
    binary (tests K Z O i j) := by
  unfold tests
  split_ifs <;> simp

theorem finite_tests_iff (U : R → Vec (Option K)) (V : C → Vec (Option K))
    (Z O : Finset (R × C)) (hd : Disjoint Z O) :
    Completable (partialMatrix U V (tests K Z O)) ↔
    ∃ (u : R → Vec K) (v : C → Vec K),
      (∀ i, agrees (U i) (u i)) ∧ (∀ j, agrees (V j) (v j)) ∧
      (∀ i j, (i, j) ∈ Z → dot (u i) (v j) = 0) ∧
      (∀ i j, (i, j) ∈ O → dot (u i) (v j) = 1) := by
  rw [dot_tests_iff]
  constructor
  · rintro ⟨u, v, hu, hv, ht⟩
    refine ⟨u, v, hu, hv, fun i j h => ?_, fun i j h => ?_⟩
    · simpa [tests, h] using ht i j
    · have hz : (i,j) ∉ Z := fun hz => Finset.disjoint_left.mp hd hz h
      simpa [tests, hz, h] using ht i j
  · rintro ⟨u, v, hu, hv, hz, ho⟩
    refine ⟨u, v, hu, hv, fun i j => ?_⟩
    unfold tests
    split_ifs with h h'
    · exact (fits_some _ _).mpr (hz i j h)
    · exact (fits_some _ _).mpr (ho i j h')
    · exact fits_none _

end FiniteTests

namespace Binary

open scoped Classical
open RankTwoGates.Binary

variable {I : Type} [Fintype I]

/-- The graph gives an actual square partial matrix with two extra rows
and columns, a zero diagonal off the pivot and a one on each edge. -/
noncomputable def graph (E : I → I → Prop) :
    Matrix (Fin 2 ⊕ I) (Fin 2 ⊕ I) (Option (ZMod 2)) :=
  partialMatrix (fun _ => (none, none)) (fun _ => (none, none))
    (fun i j => if i = j then some 0 else if E i j then some 1 else none)

omit [Fintype I] in
theorem graph_binary (E : I → I → Prop) :
    ∀ i j, binary (graph E i j) := by
  apply binary_entries
  · simp [binaryPair]
  · simp [binaryPair]
  · intro i j
    split_ifs <;> simp

theorem graph_iff (E : I → I → Prop) (hn : ∀ i, ¬ E i i) (active : ∀ i, ∃ j, E i j) :
    Completable (graph E) ↔ ∃ f : I → {v : V // v ≠ 0}, ∀ i j, E i j → f i ≠ f j := by
  rw [← colour_iff E active, graph, dot_tests_iff]
  constructor
  · rintro ⟨u, v, _, _, ht⟩
    refine ⟨u, v, fun i => ?_, fun i j he => ?_⟩
    · simpa [RankTwoCompletion.dot, RankTwoGates.Binary.dot] using ht i i
    · have h : i ≠ j := fun e => hn i (e.symm ▸ he)
      simpa [h, he, RankTwoCompletion.dot, RankTwoGates.Binary.dot] using ht i j
  · rintro ⟨u, v, h0, h1⟩
    refine ⟨u, v, fun _ => ⟨fits_none _, fits_none _⟩, fun _ => ⟨fits_none _, fits_none _⟩,
      fun i j => ?_⟩
    split_ifs with h h'
    · subst j
      exact (fits_some _ _).mpr (h0 i)
    · exact (fits_some _ _).mpr (h1 i j h')
    · exact fits_none _

end Binary

end RankTwoCompletion
