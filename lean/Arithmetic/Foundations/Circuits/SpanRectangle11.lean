import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The rectangle rank method for monotone span programs, over any field. -/
namespace SpanRectangle

open Matrix Submodule

variable {K V I X Y : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [Fintype X] [Fintype Y] [Fintype I]

omit [Fintype X] [Fintype I] in
private theorem rank_sum (B : I → Matrix X Y K) (d : ℕ) (hb : ∀ i, (B i).rank ≤ d)
    (S : Finset I) : (∑ i ∈ S, B i).rank ≤ S.card * d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul, add_comm]
    refine le_trans ?_ (Nat.add_le_add ih (hb i))
    rw [Matrix.rank, Matrix.mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- A functional separating a rejected target from the space of available vectors. -/
theorem separator (U : Submodule K V) (t : V) (ht : t ∉ U) :
    ∃ f : V →ₗ[K] K, f t = 1 ∧ ∀ v ∈ U, f v = 0 := by
  obtain ⟨g, hgt, hg⟩ := U.exists_dual_map_eq_bot_of_notMem ht inferInstance
  refine ⟨(g t)⁻¹ • g, ?_, ?_⟩
  · exact inv_mul_cancel₀ hgt
  · intro v hv
    have hz : g v ∈ U.map g := ⟨v, hv, rfl⟩
    rw [hg, mem_bot] at hz
    simp [hz]

/-- Rows are positive inputs and columns are negative inputs. Both availability
relations are indexed by the same list of vectors. The matrix supplied for a
vector agrees with A where that vector is available only on the positive side.
No condition is needed elsewhere. -/
theorem rectangle_rank (A : Matrix X Y K) (B : I → Matrix X Y K)
    (pos : X → I → Prop) (neg : Y → I → Prop) (v : I → V) (t : V)
    (hp : ∀ x, ∃ c : I → K, (∀ i, ¬ pos x i → c i = 0) ∧ ∑ i, c i • v i = t)
    (hn : ∀ y, ∃ U : Submodule K V, t ∉ U ∧ ∀ i, neg y i → v i ∈ U)
    (hrect : ∀ i x y, pos x i → ¬ neg y i → B i x y = A x y)
    (d : ℕ) (hsmall : ∀ i, (B i).rank ≤ d) :
    A.rank ≤ Fintype.card I * d := by
  classical
  choose c hc hp' using hp
  have dual (y : Y) : ∃ f : V →ₗ[K] K, f t = 1 ∧ ∀ i, neg y i → f (v i) = 0 := by
    obtain ⟨U, ht, hu⟩ := hn y
    obtain ⟨f, hf, hz⟩ := separator U t ht
    exact ⟨f, hf, fun i hi => hz _ (hu i hi)⟩
  choose f hf hz using dual
  let C (i : I) := diagonal (fun x => c x i) * B i * diagonal (fun y => f y (v i))
  have hC : ∀ i, (C i).rank ≤ d := by
    intro i
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (hsmall i))
  have hs : ∑ i, C i = A := by
    ext x y
    rw [Matrix.sum_apply]
    have h1 := congrArg (f y) (hp' x)
    simp only [map_sum, map_smul, hf, smul_eq_mul] at h1
    calc
      _ = ∑ i, (c x i * f y (v i)) * A x y := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [C]
        rw [mul_diagonal, diagonal_mul]
        by_cases hx : pos x i
        · by_cases hy : neg y i
          · simp [hz y i hy]
          · rw [hrect i x y hx hy, mul_right_comm]
        · simp [hc x i hx]
      _ = A x y := by rw [← Finset.sum_mul, h1, one_mul]
  rw [← hs]
  exact rank_sum C d hC Finset.univ

end SpanRectangle
