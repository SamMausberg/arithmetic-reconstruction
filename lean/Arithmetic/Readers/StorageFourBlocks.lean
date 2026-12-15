import Arithmetic.Readers.StorageBlocks

/-!
The four-reader optimum at every block length, including its
half-integrality and exact two-copy attainment.
-/
noncomputable section
open scoped Classical
namespace ExactStorage

variable {K V C : Type*} [Field K] [AddCommGroup V] [Module K V]

section Rank
variable [FiniteDimensional K V] (A B D E : Submodule K V)

lemma orderPrice_nonneg : 0 ≤ orderPrice A B D E := by
  have a : rd A ≤ dimV K V := (rd_mono le_top).trans_eq (rd_top K V)
  have b : rd B ≤ rd (B ⊔ A) := rd_mono le_sup_left
  have d : rd D ≤ rd ((D ⊔ A) ⊓ (D ⊔ B)) := rd_mono (le_inf le_sup_left le_sup_left)
  have e := rd_mono (le_pool E A B D)
  exact add_nonneg (add_nonneg (add_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b))
    (sub_nonneg.mpr d)) (sub_nonneg.mpr e)

lemma fourRate_nonneg : 0 ≤ fourRate A B D E := by
  have p := orderPrice_nonneg A B D E
  rw [orderPrice_eq] at p
  apply p.trans
  exact add_le_add le_rfl ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_left _ _)))

theorem fourRate_half : ∃ n : ℕ, (n : ℝ) = 2 * fourRate A B D E := by
  obtain ⟨z,hz⟩ := base_int A B D E
  have i : ∃ y : ℤ, (y : ℝ) = 2 * fourRate A B D E := by
    let a : ℤ := defectN A B D E
    let b : ℤ := defectN B A D E
    let d : ℤ := defectN D A B E
    let e : ℤ := defectN E A B D
    refine ⟨2*z + max (2*max (max a b) (max d e)) (a+b+d+e),?_⟩
    simp only [a,b,d,e,Int.cast_add,Int.cast_mul,Int.cast_max,Int.cast_ofNat,
      Int.cast_natCast,defectN_cast,hz]
    rw [fourRate,mul_add,mul_max_of_nonneg (largestDefect A B D E) _ (by norm_num : (0:ℝ) ≤ 2),mul_div_cancel₀
      _ (by norm_num : (2:ℝ) ≠ 0),largestDefect,totalDefect]
  obtain ⟨y,hy⟩ := i
  have hp : 0 ≤ (y : ℝ) := hy.symm ▸ mul_nonneg (by norm_num) (fourRate_nonneg A B D E)
  have yp : 0 ≤ y := by exact_mod_cast hp
  exact ⟨y.toNat, by rw [←hy]; exact_mod_cast Int.toNat_of_nonneg yp⟩
end Rank

variable [Fintype K] [Fintype V]
variable {N : ℕ} {A B D E : Submodule K V} {s : (Fin N → V) → C → K}

theorem Adaptive.four_block_lower [Fintype C]
    {ua : (Fin N → V) → Fin (demand (block N A)) → Option C}
    {ub : (Fin N → V) → Fin (demand (block N B)) → Option C}
    {ud : (Fin N → V) → Fin (demand (block N D)) → Option C}
    {ue : (Fin N → V) → Fin (demand (block N E)) → Option C}
    (a : Adaptive (block N A) s ua) (b : Adaptive (block N B) s ub)
    (d : Adaptive (block N D) s ud) (e : Adaptive (block N E) s ue) :
    ⌈(N : ℝ) * fourRate A B D E⌉₊ ≤ Fintype.card C := by
  rw [←fourRate_block]
  exact a.four_lower b d e

theorem four_block_exact (N : ℕ) (A B D E : Submodule K V) :
    ∃ S : Bank K (Fin N → V), S.card = ⌈(N : ℝ) * fourRate A B D E⌉₊ ∧
      HasFixed S (block N A) ∧ HasFixed S (block N B) ∧
      HasFixed S (block N D) ∧ HasFixed S (block N E) := by
  rw [←fourRate_block]
  exact four_exact _ _ _ _

theorem four_double_exact (A B D E : Submodule K V) :
    ∃ S : Bank K (Fin 2 → V), (S.card : ℝ) = 2 * fourRate A B D E ∧
      HasFixed S (block 2 A) ∧ HasFixed S (block 2 B) ∧
      HasFixed S (block 2 D) ∧ HasFixed S (block 2 E) := by
  obtain ⟨S,hs,w⟩ := four_block_exact 2 A B D E
  obtain ⟨n,hn⟩ := fourRate_half A B D E
  rw [Nat.cast_ofNat,←hn,Nat.ceil_natCast] at hs
  exact ⟨S,hs.symm ▸ hn,w⟩

end ExactStorage
end
