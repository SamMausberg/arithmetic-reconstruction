import Arithmetic.Arrangements.Tensors.TensorMultiplicity

/-!
# Descent from corrections to the full-support classification

Suppose each proper sublist with at least two labels admits a correction
that is the identity modulo the global ideal and belongs to the ideal on
that sublist. On a full-support indecomposable summand its compression
is injective. A relation of minimal proper support would be killed by
that compression, because each term in the sublist ideal shortens support.
This proves the circuit and multiplicity conclusions without assuming
locality of endomorphism rings or uniqueness of direct-sum decompositions.
-/

namespace TensorSummands

open LinearMap Finset

variable {K I V W : Type*} [DivisionRing K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [Fintype I]

/-- The two ideal memberships needed from the tensor construction at
the preceding exponent. The second uses only the restricted labels. -/
def Corrections (X : I → Submodule K V) : Prop :=
  ∀ H : Finset I, H ≠ univ → 2 ≤ H.card →
    ∃ F : Module.End K V, 1 - F ∈ ideal X ∧
      F ∈ ideal (fun i : H => X i.val)

variable {X : I → Submodule K V} {Y : I → Submodule K W}

theorem Corrections.direct [FiniteDimensional K W] [Nonempty I]
    (h : Corrections X) (hy : Indecomposable Y) (hf : Full Y)
    (hsum : Summand Y X) : ProperDirect Y := by
  classical
  obtain ⟨s,p,hs,hp,hps⟩ := hsum
  have aux (H : Finset I) : H ≠ univ → ∀ z : I → W,
      (∀ i, z i ∈ Y i) → (∀ i, i ∉ H → z i = 0) →
      ∑ i, z i = 0 → ∀ i, z i = 0 := by
    induction H using Finset.strongInductionOn with
    | _ H ih =>
      intro hH z hz hsup hzero
      by_cases hcard : 2 ≤ H.card
      · obtain ⟨F,hd,hF⟩ := h H hH hcard
        have inj := (correction_bijective hy hf hs hp hps hd).1
        have null (f : Module.End K V) (hm : f ∈ ideal (fun i : H => X i.val)) :
            ∀ i, p (f (s (z i))) = 0 := by
          induction hm using AddSubgroup.closure_induction with
          | mem f hm =>
            obtain ⟨hp',k,hk⟩ := hm
            apply ih (H.erase k.val) (erase_ssubset k.property)
              (fun he => hH (eq_univ_of_forall fun i => mem_of_mem_erase
                (show i ∈ H.erase k.val by rw [he]; exact mem_univ i)))
              (fun i => p (f (s (z i))))
            · intro i
              by_cases hi : i ∈ H
              · exact hp i _ (hp' ⟨i,hi⟩ _ (hs i _ (hz i)))
              · simp [hsup i hi]
            · intro i hi
              by_cases hi' : i ∈ H
              · have he : i = k.val := by
                  by_contra hn
                  exact hi (mem_erase.mpr ⟨hn,hi'⟩)
                subst i
                rw [hk _ (hs _ _ (hz _)), map_zero]
              · simp [hsup i hi']
            · rw [← map_sum, ← map_sum, ← map_sum, hzero, map_zero, map_zero, map_zero]
          | zero => intro i; simp
          | add f g _ _ ha hb => intro i; rw [add_apply, map_add, ha, hb, add_zero]
          | neg f _ ha => intro i; rw [neg_apply, map_neg, ha, neg_zero]
        intro i
        apply inj
        rw [map_zero]
        exact null F hF i
      · intro i
        by_cases hi : i ∈ H
        · have h1 : H.card ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hcard)
          rw [Finset.sum_eq_single i] at hzero
          · exact hzero
          · intro j _ hj
            exact hsup j (fun hj' => hj (Finset.card_le_one.mp h1 j hj' i hi))
          · simp
        · exact hsup i hi
  intro x hx k hk
  have ne : (univ : Finset I).erase k ≠ univ :=
    fun he => notMem_erase k univ (he.symm ▸ mem_univ k)
  have hz := aux (univ.erase k) ne (fun i => (x i).val) (fun i => (x i).property)
    (fun i hi => by
      have he : i = k := by
        by_contra hn
        exact hi (mem_erase.mpr ⟨hn,mem_univ i⟩)
      subst i
      change (x k).val = 0
      rw [hk]
      rfl) hx
  exact funext fun i => Subtype.ext (hz i)

theorem Corrections.circuit [FiniteDimensional K W] [Nontrivial I]
    (h : Corrections X) (hy : Indecomposable Y) (hf : Full Y)
    (hsum : Summand Y X) : Circuit Y :=
  hy.circuit hf (h.direct hy hf hsum)


/-- An arrangement decomposition yields the alternating formula directly
from the two ideal memberships for every proper sublist. -/
theorem Corrections.multiplicity [Nontrivial I] (h : Corrections X)
    {J : Type*} [Fintype J] {U : J → Type*}
    [∀ j, AddCommGroup (U j)] [∀ j, Module K (U j)] [∀ j, FiniteDimensional K (U j)]
    (A : ∀ j, I → Submodule K (U j))
    (e : ((j : J) → U j) ≃ₗ[K] V)
    (he : ∀ i x, e x ∈ X i ↔ ∀ j, x j ∈ A j i)
    [DecidablePred fun j => Full (A j)] (hdec : ∀ j, Indecomposable (A j)) :
    alternating (rankOn X) = (univ.filter (fun j => Full (A j))).card := by
  classical
  apply TensorSummands.multiplicity A e he hdec
  intro j hj
  apply h.direct (hdec j) hj
  refine ⟨e.toLinearMap.comp (LinearMap.single K U j),
    (LinearMap.proj j).comp e.symm.toLinearMap, ?_, ?_, ?_⟩
  · intro i x hx
    change e (Pi.single j x) ∈ X i
    refine (he i _).mpr fun k => ?_
    by_cases hk : k = j
    · subst k
      rw [Pi.single_eq_same]
      exact hx
    · rw [Pi.single_eq_of_ne hk]
      exact (A k i).zero_mem
  · intro i x hx
    exact (he i (e.symm x)).mp (by rwa [e.apply_symm_apply]) j
  · intro x
    change e.symm (e (Pi.single j x)) j = x
    rw [e.symm_apply_apply, Pi.single_eq_same]

end TensorSummands
