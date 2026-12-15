import Arithmetic.Bases.LabelledGirth.RotaGirthPlantDef

/-!
# Partition into blocks wide enough for rainbow bases

Remove a block of size `k` as long as at least `2*k` indices remain, leaving
a final block with size in the interval `[k, 2*k)`. Block names are indices.
-/
open scoped Classical

noncomputable section
namespace Rota.Girth.Seed

variable {ι : Type*} [Fintype ι]

private theorem split_aux {k : ℕ} (hk : 0 < k) (m : ℕ)
    (X : Set ι) (hcard : X.ncard = m) (hm : k ≤ m) :
    ∃ φ : ι → ι, ∀ j ∈ X, φ j ∈ X ∧
      k ≤ {i | i ∈ X ∧ φ i = φ j}.ncard ∧
      {i | i ∈ X ∧ φ i = φ j}.ncard < 2 * k := by
  induction m using Nat.strong_induction_on generalizing X with
  | h m ih =>
    by_cases hlast : m < 2 * k
    · obtain ⟨r, hr⟩ := (Set.ncard_pos (Set.toFinite X)).mp (by omega)
      refine ⟨fun _ ↦ r, fun j _ ↦ ⟨hr, ?_⟩⟩
      simpa [hcard] using And.intro hm hlast
    obtain ⟨T, hTX, hT⟩ := Set.exists_subset_card_eq (show k ≤ X.ncard by omega)
    obtain ⟨r, hr⟩ := (Set.ncard_pos (Set.toFinite T)).mp (by omega)
    have hdiff := Set.ncard_diff_add_ncard_of_subset hTX
    obtain ⟨ψ, hψ⟩ := ih (X \ T).ncard (by omega) (X \ T) rfl (by omega)
    let φ : ι → ι := fun i ↦ if i ∈ T then r else ψ i
    have hne : ∀ i ∈ X \ T, ψ i ≠ r :=
      fun i hi he ↦ (hψ i hi).1.2 (he.symm ▸ hr)
    refine ⟨φ, ?_⟩
    intro j hj
    by_cases hjT : j ∈ T
    · have he : {i | i ∈ X ∧ φ i = φ j} = T := by
        ext i
        change i ∈ X ∧ φ i = φ j ↔ i ∈ T
        constructor
        · rintro ⟨hi, hij⟩
          by_contra hn
          exact hne i ⟨hi, hn⟩ (by simpa [φ, hn, hjT] using hij)
        · exact fun hi ↦ ⟨hTX hi, by simp [φ, hi, hjT]⟩
      rw [he, hT]
      exact ⟨by simpa [φ, hjT] using hTX hr, by omega, by omega⟩
    have hj' : j ∈ X \ T := ⟨hj, hjT⟩
    have he : {i | i ∈ X ∧ φ i = φ j} = {i | i ∈ X \ T ∧ ψ i = ψ j} := by
      ext i
      change i ∈ X ∧ φ i = φ j ↔ i ∈ X \ T ∧ ψ i = ψ j
      constructor
      · rintro ⟨hi, hij⟩
        have hiT : i ∉ T := fun h ↦ hne j hj' (by simpa [φ, h, hjT] using hij.symm)
        exact ⟨⟨hi, hiT⟩, by simpa [φ, hiT, hjT] using hij⟩
      · rintro ⟨hi, hij⟩
        exact ⟨hi.1, by simpa [φ, hi.2, hjT] using hij⟩
    rw [he]
    exact ⟨by simpa [φ, hjT] using (hψ j hj').1.1, (hψ j hj').2⟩

/-- Partition the common index set, enforcing both width and room for sampling. -/
theorem blocks {n d a : ℕ} (hn : Fintype.card ι = n)
    (hd : 0 < d) (ha : 0 < a) (hbig : 100 * a * d ≤ n) :
    ∃ φ : ι → ι, ∀ j, 4 * d ≤ {i | φ i = φ j}.ncard ∧
      a * {i | φ i = φ j}.ncard ≤ n := by
  have hk : 4 * d ≤ n := (Nat.mul_le_mul_right d (show 4 ≤ 100 * a by omega)).trans hbig
  have hcard : (Set.univ : Set ι).ncard = n := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, hn]
  obtain ⟨φ, hφ⟩ := split_aux (by omega : 0 < 4 * d) n Set.univ hcard hk
  refine ⟨φ, fun j ↦ ?_⟩
  have hw := (hφ j (Set.mem_univ _)).2
  simp only [Set.mem_univ, true_and] at hw
  refine ⟨hw.1, (Nat.mul_le_mul_left a hw.2.le).trans ?_⟩
  rw [show a * (2 * (4 * d)) = 8 * (a * d) by ring]
  rw [Nat.mul_assoc] at hbig
  omega

end Rota.Girth.Seed
