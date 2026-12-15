import Arithmetic.Foundations.Circuits.RankCost13
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Nat.Log

/-!
# Recovering grouped coefficients from short lists of repetitions
The columns of the observation matrix are marked subsets. Its rows ask
whether a prescribed set is contained in the marks. The input to the
reconstruction is the family of possible marks, not its coefficients.
-/
namespace Repetitions14
open Finset Module
noncomputable section
universe u
variable {I : Type u} [Fintype I] [DecidableEq I]
variable {K : Type*} [Field K]
variable (A : Finset (Finset I))

/-- Extend an array indexed by a finite family by zero outside it. -/
def extend (x : A → K) (R : Finset I) : K :=
  if h : R ∈ A then x ⟨R,h⟩ else 0

/-- The low order moments determine a coefficient vector on a known support. -/
theorem zero_of_low (x : A → K)
    (hx : ∀ S : Finset I, S.card ≤ Nat.log 2 A.card →
      RankCost.moment (extend A x) S = 0) : x = 0 := by
  have small : RankCost.support (extend A x) ⊆ A := by
    intro R h
    by_contra hR
    exact RankCost.mem_support.mp h (by simp [extend, hR])
  have he : extend A x = 0 := by
    by_contra hn
    have lower := RankCost.support_bound _ (r := (Nat.log 2 A.card).succ)
      hn (fun S h => hx S (Nat.le_of_lt_succ h))
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) A.card).not_ge
      (lower.trans (card_le_card small))
  funext R
  simpa [extend, R.property] using congrFun he R.val

abbrev Test := {S : Finset I // S.card ≤ Nat.log 2 A.card}

omit [Fintype I] [DecidableEq I] in
/-- The order of a test controls the factor lost in filtering the circuit. -/
theorem filter_cost (ha : A.card ≠ 0) (S : Test A) :
    8 ^ S.val.card ≤ A.card ^ 3 := by
  calc
    8 ^ S.val.card = (2 ^ S.val.card) ^ 3 := by
      rw [show 8 = 2 ^ (3:ℕ) by decide, ← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left
      ((Nat.pow_le_pow_right (by decide : 0 < 2) S.property).trans
        (Nat.pow_log_le_self 2 ha)) 3

def query (S : Test A) : (A → K) →ₗ[K] K where
  toFun x := RankCost.moment (extend A x) S.val
  map_add' x y := by
    simp only [RankCost.moment, ← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    by_cases h : z ∈ A <;> simp [extend,h]
  map_smul' a x := by
    simp only [RankCost.moment, RingHom.id_apply, smul_eq_mul, mul_sum]
    apply sum_congr rfl
    intro z _
    by_cases h : z ∈ A <;> simp [extend,h]

/-- A fixed choice of at most one test per possible pattern suffices.
The index type J, chosen tests q, and linear decoder do not depend on x. -/
theorem short_decoder (K : Type*) [Field K] :
    ∃ (J : Type u) (_ : Fintype J) (q : J → Test A)
      (decode : (J → K) →ₗ[K] (A → K)),
      Fintype.card J = A.card ∧ Function.Injective q ∧
      ∀ x : A → K, decode (fun j => query A (q j) x) = x := by
  classical
  obtain ⟨J, q, hq, hspan, hli⟩ := exists_linearIndependent' K (query (K := K) A)
  letI : Finite J := Finite.of_injective q hq
  letI : Fintype J := Fintype.ofFinite J
  let readout : (A → K) →ₗ[K] (J → K) := LinearMap.pi (fun j => query A (q j))
  have hker : LinearMap.ker readout = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hz : Submodule.span K (Set.range (query (K := K) A)) ≤
        LinearMap.ker (LinearMap.applyₗ (R := K) (M₂ := K) x) := by
      rw [← hspan]
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact LinearMap.mem_ker.mpr (congrFun hx j)
    apply zero_of_low A x
    intro S hS
    exact LinearMap.mem_ker.mp (hz (Submodule.subset_span
      (show query (K := K) A ⟨S,hS⟩ ∈ Set.range (query (K := K) A) from ⟨_,rfl⟩)))
  obtain ⟨dec,hdec⟩ := readout.exists_leftInverse_of_injective hker
  refine ⟨J, inferInstance, q, dec, ?_, hq, fun x => DFunLike.congr_fun hdec x⟩
  apply le_antisymm
  · have upper : Fintype.card J ≤ finrank K (Module.Dual K (A → K)) :=
      hli.fintype_card_le_finrank
    simpa [Subspace.dual_finrank_eq, finrank_pi] using upper
  · simpa [finrank_pi] using LinearMap.finrank_le_finrank_of_injective
      (LinearMap.ker_eq_bot.mp hker)

/-- Bounds the number of choices of one successor per vertex in terms of
the total surplus over one outgoing edge per vertex. -/
theorem successor_budget {ι : Type*} (S : Finset ι) (d : ι → ℕ)
    (pos : ∀ i ∈ S, 0 < d i) :
    ∏ i ∈ S, d i ≤ 2 ^ (∑ i ∈ S, (d i - 1)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have h := pos i (by simp)
    have each : d i ≤ 2 ^ (d i - 1) := by
      have grow (n : ℕ) : n + 1 ≤ 2 ^ n := by
        induction n with
        | zero => simp
        | succ n step => rw [pow_succ]; omega
      have a := grow (d i - 1)
      omega
    rw [prod_insert hi, sum_insert hi, pow_add]
    exact Nat.mul_le_mul each (ih (fun j hj => pos j (mem_insert_of_mem hj)))


end
end Repetitions14
