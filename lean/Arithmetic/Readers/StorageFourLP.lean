import Arithmetic.Readers.StorageFourBlocks
import Arithmetic.Readers.StorageLPLower
import Arithmetic.Readers.StorageLPTypes
import Mathlib.Tactic.FinCases

/-!
Exact equality of the dimension formula with the canonical LP.
The LP minimum is computed over real weights. The construction
takes just two copies over the given field.
-/
noncomputable section
open scoped Classical
namespace ExactStorage

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V] (A : Fin 4 → Submodule K V)

lemma four_double_bank :
    ∃ S : Bank K (Fin 2 → V), (S.card : ℝ) ≤ 2 * fourRate (A 0) (A 1) (A 2) (A 3) ∧
      ∀ i, Detect S ⊤ (block 2 (A i)) := by
  let T := fun i => block 2 (A i)
  obtain ⟨P,Q,R,X,Y,Z,k,t⟩ :=
    pack_pairs (rfl : deep (T 0) (T 1) (T 2) (T 3) = deep (T 0) (T 1) (T 2) (T 3))
  obtain ⟨S,hs,a,b,d,e⟩ := (k.store rfl).attain
  refine ⟨S,?_,?_⟩
  · obtain ⟨n,hn⟩ := fourRate_half (A 0) (A 1) (A 2) (A 3)
    unfold T at t
    rw [fourRate_block,Nat.cast_ofNat,←hn,Nat.ceil_natCast] at t
    exact (hs.trans t).trans_eq hn
  · intro i
    fin_cases i
    · exact a
    · exact b
    · exact d
    · exact e

theorem four_lp :
    IsLeast {r : ℝ | ∃ z : Finset (Fin 4) → ℝ, TypeLP A z ∧ r = ∑ t, z t}
      (fourRate (A 0) (A 1) (A 2) (A 3)) := by
  have low (z : Finset (Fin 4) → ℝ) (h : TypeLP A z) :=
    (h.row 0).four_lower (h.row 1) (h.row 2) (h.row 3) h.nonneg
  constructor
  · obtain ⟨S,hs,detect⟩ := four_double_bank A
    obtain ⟨z,hz,price⟩ := lp_of_bank (by norm_num) detect
    rw [Nat.cast_ofNat] at price
    exact ⟨z,hz,le_antisymm (low z hz) (by linarith only [hs,price])⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact low z hz

end ExactStorage
end
