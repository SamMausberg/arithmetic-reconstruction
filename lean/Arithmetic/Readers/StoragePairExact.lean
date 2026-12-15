import Arithmetic.Readers.StoragePairLower

/-!
The arbitrary-reader theorem when every triple intersection vanishes.
The adaptive lower bound has the fixed-address LP rate at every length.
Linear banks attain it at every even length. An odd length incurs at
most half the doubled saving in additional cells.
-/
noncomputable section
open scoped Classical
namespace ExactStorage

variable {K V C I : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [Fintype I] [DecidableEq I] [Fintype V] [Fintype K]
variable {A : I → Submodule K V}

theorem Adaptive.pair_block_lower [Fintype C] (nt : NoTriple A) {N : ℕ}
    {s : (Fin N → V) → C → K}
    {u : (i : I) → (Fin N → V) → Fin (demand (block N (A i))) → Option C}
    (p : ∀ i, Adaptive (block N (A i)) s (u i)) :
    ⌈(N : ℝ) * pairRate A⌉₊ ≤ Fintype.card C :=
  Nat.ceil_le.mpr (nt.reader_block_lower (fun i => (p i).reader))

theorem pair_fixed_lower (nt : NoTriple A) {N : ℕ} {S : Bank K (Fin N → V)}
    (h : ∀ i, HasFixed S (block N (A i))) :
    (N : ℝ) * pairRate A ≤ S.card := by
  choose u p using h
  simpa only [Fintype.card_coe] using
    nt.reader_block_lower (fun i => (p i).reader)

theorem even_pair_exact (nt : NoTriple A) (n : ℕ) :
    ∃ S : Bank K (Fin (2*n) → V), (S.card : ℝ) = 2 * n * pairRate A ∧
      ∀ i, HasFixed S (block (2*n) (A i)) := by
  obtain ⟨S,t,d⟩ := even_pair_bank A n
  have r := fun i => (d i).fixed
  have low := pair_fixed_lower nt r
  rw [Nat.cast_mul,Nat.cast_ofNat] at low
  exact ⟨S,le_antisymm t low,r⟩

theorem pair_block_gap (nt : NoTriple A) (N : ℕ) :
    ∃ S : Bank K (Fin N → V), (N : ℝ) * pairRate A ≤ S.card ∧
      (S.card : ℝ) ≤ N * pairRate A + (doubledSaving A : ℝ) / 2 ∧
      ∀ i, HasFixed S (block N (A i)) := by
  obtain ⟨S,t,r⟩ := pair_fixed A N
  refine ⟨S,pair_fixed_lower nt r,?_,r⟩
  have b : (N : ℝ) ≤ 2*((N/2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show N ≤ 2*(N/2)+1 by omega)
  have a := mul_le_mul_of_nonneg_right b
    (Nat.cast_nonneg (doubledSaving A) : (0:ℝ) ≤ _)
  rw [pairRate]
  linarith only [a,t]

end ExactStorage
end
