import Arithmetic.Arrangements.Tensors.TensorCircuit
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# The signed multiplicity formula in Theorem 12.8

The alternating sum of sublist ranks vanishes when a label is missing
and equals one for a circuit. Consequently it counts full-support terms
in any additive decomposition with circuits as the only full-support terms.
-/

noncomputable section

namespace TensorSummands

open LinearMap Module Finset

variable {K I V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Dimension of the sum of the spaces in a sublist. -/
def rankOn (X : I → Submodule K V) (H : Finset I) : ℤ :=
  finrank K ↥(⨆ i ∈ H, X i)

variable [Fintype I]

theorem total_range (X : I → Submodule K V) : range (total X) = ⨆ i, X i := by
  classical
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    rw [total_apply]
    exact Submodule.sum_mem _ (fun i _ => Submodule.mem_iSup_of_mem i (x i).property)
  · apply iSup_le
    intro i x hx
    exact ⟨Pi.single i (⟨x,hx⟩ : X i), total_single X i ⟨x,hx⟩⟩

variable {X : I → Submodule K V}

theorem Circuit.rank_proper [FiniteDimensional K V] (h : Circuit X)
    (H : Finset I) (hH : H ≠ univ) : rankOn X H = H.card := by
  classical
  have hh : ∃ i, i ∉ H := by
    by_contra! h'
    exact hH (eq_univ_of_forall h')
  obtain ⟨i,hi⟩ := hh
  let T : I → Submodule K V := fun j => if j ∈ H then X j else ⊥
  have leT (j : I) : T j ≤ X j := by
    by_cases hj : j ∈ H <;> simp [T,hj]
  have hk : ker (total T) = ⊥ := by
    apply ker_eq_bot'.mpr
    intro x hx
    let y : (j : I) → X j := fun j => ⟨(x j).val, leT j (x j).property⟩
    have hy : ∑ j, (y j).val = 0 := (total_apply T x).symm.trans hx
    have hyi : y i = 0 := by
      apply Subtype.ext
      have ht := (x i).property
      have heq : T i = ⊥ := if_neg hi
      exact (show (x i).val ∈ (⊥ : Submodule K V) from heq ▸ ht)
    have hz := h.direct y hy i hyi
    funext j
    exact Subtype.ext (congrArg (fun w : X j => w.val) (congrFun hz j))
  have hrt : range (total T) = ⨆ j ∈ H, X j := by
    rw [total_range]
    apply le_antisymm
    · apply iSup_le
      intro j
      by_cases hj : j ∈ H
      · exact le_iSup_of_le j (le_iSup_of_le hj (leT j))
      · simp [T,hj]
    · exact iSup_le fun j => iSup_le fun hj =>
        le_iSup_of_le j (by simp [T,hj])
  have ht (j : I) : finrank K (T j) = if j ∈ H then 1 else 0 := by
    by_cases hj : j ∈ H
    · rw [show T j = X j from if_pos hj, if_pos hj, h.lines]
    · rw [show T j = ⊥ from if_neg hj, if_neg hj, finrank_bot]
  have hf := (total T).finrank_range_add_finrank_ker
  rw [hk, finrank_bot, add_zero, finrank_pi_fintype, hrt] at hf
  unfold rankOn
  rw [hf]
  simp [ht]

theorem Circuit.rank_all (h : Circuit X) :
    rankOn X univ + 1 = (Fintype.card I : ℤ) := by
  have he : (⨆ i, X i) = ⊤ := (total_range X).symm.trans h.spanning
  unfold rankOn
  have hu : (⨆ i ∈ (univ : Finset I), X i) = ⊤ := by simp [he]
  rw [hu, finrank_top]
  exact_mod_cast h.dimension

/-- The alternating measurement of a rank profile. -/
def alternating (r : Finset I → ℤ) : ℤ :=
  (-1) ^ (Fintype.card I + 1) * ∑ H ∈ univ.powerset, (-1) ^ H.card * r H

theorem alternating_missing [DecidableEq I] (r : Finset I → ℤ) (i : I)
    (h : ∀ H, i ∉ H → r (insert i H) = r H) : alternating r = 0 := by
  unfold alternating
  let S : Finset I := univ.erase i
  have hs : i ∉ S := notMem_erase _ _
  have he : insert i S = univ := insert_erase (mem_univ i)
  rw [← he, sum_powerset_insert hs, ← sum_add_distrib]
  suffices ∀ H ∈ S.powerset,
      (-1 : ℤ) ^ H.card * r H + (-1) ^ (insert i H).card * r (insert i H) = 0 by
    rw [Finset.sum_eq_zero this, mul_zero]
  intro H hH
  have hi : i ∉ H := fun hi => hs ((mem_powerset.mp hH) hi)
  rw [card_insert_of_notMem hi, h H hi, pow_succ]
  simp

theorem missing_count (i : I) (hi : X i = ⊥) : alternating (rankOn X) = 0 := by
  classical
  apply alternating_missing _ i
  intro H _
  have he : (⨆ j ∈ insert i H, X j) = ⨆ j ∈ H, X j := by
    rw [Finset.iSup_insert]
    simp [hi]
  exact congrArg (fun S : Submodule K V => (finrank K S : ℤ)) he

theorem alternating_card [Nontrivial I] :
    alternating (fun H : Finset I => (H.card : ℤ)) = 0 := by
  classical
  obtain ⟨i,j,hij⟩ := exists_pair_ne I
  unfold alternating
  let S : Finset I := univ.erase i
  have hs : i ∉ S := notMem_erase _ _
  have he : insert i S = univ := insert_erase (mem_univ i)
  have hn : S.Nonempty := ⟨j, mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩⟩
  rw [← he, sum_powerset_insert hs, ← sum_add_distrib]
  have hh (H : Finset I) (hH : H ∈ S.powerset) :
      (-1 : ℤ) ^ H.card * H.card + (-1) ^ (insert i H).card * (insert i H).card =
        -((-1) ^ H.card) := by
    have hi : i ∉ H := fun hi => hs ((mem_powerset.mp hH) hi)
    rw [card_insert_of_notMem hi, pow_succ, Nat.cast_add, Nat.cast_one, mul_add]
    simp
  rw [Finset.sum_congr rfl hh, Finset.sum_neg_distrib,
    sum_powerset_neg_one_pow_card_of_nonempty hn, neg_zero, mul_zero]

theorem Circuit.count [FiniteDimensional K V] [Nontrivial I] (h : Circuit X) :
    alternating (rankOn X) = 1 := by
  classical
  have hc := alternating_card (I := I)
  unfold alternating at hc ⊢
  have he (H : Finset I) :
      (-1 : ℤ) ^ H.card * rankOn X H =
        (-1 : ℤ) ^ H.card * H.card - (if H = univ then (-1) ^ (Fintype.card I) else 0) := by
    by_cases hu : H = univ
    · subst H
      rw [if_pos rfl, card_univ, ← h.rank_all, mul_add, mul_one, add_sub_cancel_right]
    · rw [if_neg hu, sub_zero, h.rank_proper H hu]
  have hs (n : ℕ) : (-1 : ℤ) ^ n * (-1) ^ n = 1 := by
    rw [← mul_pow]
    simp
  simp_rw [he]
  rw [sum_sub_distrib, mul_sub, hc, zero_sub]
  simp [pow_succ, hs]


section Decomposition

variable {J : Type*} [Fintype J] {W : J → Type*}
  [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)] [∀ j, FiniteDimensional K (W j)]
  (A : ∀ j, I → Submodule K (W j))
  (e : ((j : J) → W j) ≃ₗ[K] V)
  (he : ∀ i x, e x ∈ X i ↔ ∀ j, x j ∈ A j i)

include he in
/-- Sublist dimensions are additive under an actual direct sum of arrangements. -/
theorem rankOn_decomposition (H : Finset I) :
    rankOn X H = ∑ j, rankOn (A j) H := by
  classical
  let T : Submodule K V := ⨆ i ∈ H, X i
  let R : ∀ j, Submodule K (W j) := fun j => ⨆ i ∈ H, A j i
  have hin (j : J) : R j ≤ T.comap (e.toLinearMap.comp (LinearMap.single K W j)) := by
    refine iSup_le fun i => iSup_le fun hi => ?_
    intro x hx
    have hm : e (Pi.single j x) ∈ X i := by
      refine (he i _).mpr fun k => ?_
      by_cases hk : k = j
      · subst k
        rw [Pi.single_eq_same]
        exact hx
      · rw [Pi.single_eq_of_ne hk]
        exact (A k i).zero_mem
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi hm)
  have hout (j : J) : T ≤ (R j).comap ((LinearMap.proj j).comp e.symm.toLinearMap) := by
    refine iSup_le fun i => iSup_le fun hi => ?_
    intro x hx
    have hm : e.symm x j ∈ A j i :=
      (he i _).mp (by rwa [e.apply_symm_apply]) j
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi hm)
  let b : ((j : J) → R j) →ₗ[K] ((j : J) → W j) :=
    LinearMap.pi (fun j => (R j).subtype.comp (LinearMap.proj j))
  let f := e.toLinearMap.comp b
  have hf (x : (j : J) → R j) : f x ∈ T := by
    change e (b x) ∈ T
    rw [← Finset.univ_sum_single (b x), map_sum]
    exact T.sum_mem (fun j _ => hin j (x j).property)
  have hb : Function.Bijective (f.codRestrict T hf) := by
    constructor
    · intro x y h
      have h' : e (b x) = e (b y) := congrArg Subtype.val h
      funext j
      exact Subtype.ext (congrFun (e.injective h') j)
    · intro y
      refine ⟨fun j => ⟨e.symm y.val j, hout j y.property⟩, ?_⟩
      exact Subtype.ext (e.apply_symm_apply y.val)
  have hdim := (LinearEquiv.ofBijective _ hb).finrank_eq
  rw [finrank_pi_fintype] at hdim
  change (finrank K T : ℤ) = ∑ j, (finrank K (R j) : ℤ)
  rw [← hdim, Nat.cast_sum]

include he in
/-- The alternating rank sum counts the full-support summands. Only the
directness of proper sublists in full-support terms is required. -/
theorem multiplicity [Nontrivial I] [DecidablePred fun j => Full (A j)]
    (hdec : ∀ j, Indecomposable (A j))
    (hd : ∀ j, Full (A j) → ProperDirect (A j)) :
    alternating (rankOn X) = (univ.filter (fun j => Full (A j))).card := by
  classical
  have hterm (j : J) :
      alternating (rankOn (A j)) = if Full (A j) then (1 : ℤ) else 0 := by
    by_cases hj : Full (A j)
    · rw [if_pos hj]
      exact ((hdec j).circuit hj (hd j hj)).count
    · rw [if_neg hj]
      have hex : ∃ i, A j i = ⊥ := by
        by_contra! hn
        exact hj (fun i => Submodule.exists_mem_ne_zero_of_ne_bot (hn i))
      obtain ⟨i,hi⟩ := hex
      exact missing_count i hi
  calc
    alternating (rankOn X) = ∑ j, alternating (rankOn (A j)) := by
      unfold alternating
      simp_rw [rankOn_decomposition A e he, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by simp_rw [hterm]; rw [Finset.sum_boole]

end Decomposition

end TensorSummands
