import Arithmetic.Arrangements.Orbits.OrbitSlice

/-!
An elementary substitute for passing to the completion. A power
of the point ideal is in the square denominator ideal locally.
We retain a single multiplier that is a unit at the point.
-/
noncomputable section
namespace Orbit.Slice
variable {R : Type} [CommRing R] {m : Ideal R} [m.IsPrime]

theorem outside {S : Set (Ideal R)} (f : S.Finite) (avoid : ∀ p ∈ S, ¬p ≤ m) :
    ∃ u : R, u ∉ m ∧ ∀ p ∈ S, u ∈ p := by
  classical
  induction S, f using Set.Finite.induction_on with
  | empty => exact ⟨1,Ideal.IsPrime.one_notMem ‹_›,by simp⟩
  | @insert p S _ _ ih =>
    obtain ⟨v,hv,hv'⟩ := ih (fun q h => avoid q (Set.mem_insert_of_mem _ h))
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (show ¬(p:Set R) ⊆ m from
      avoid p (Set.mem_insert _ _))
    refine ⟨x*v,fun h => ((show m.IsPrime by infer_instance).mem_or_mem h).elim hx' hv,?_⟩
    rintro q h
    rcases Set.mem_insert_iff.mp h with rfl|h
    · exact q.mul_mem_right _ hx
    · exact q.mul_mem_left _ (hv' q h)

variable [IsNoetherianRing R] {h : R}

theorem multiplier (hm : m ∈ (Ideal.span {h}).minimalPrimes) :
    ∃ (n : ℕ) (u : R), n ≠ 0 ∧ u ∉ m ∧ ∀ x ∈ m^n, h^2 ∣ u*x := by
  classical
  let D := Ideal.span ({h} : Set R)
  let S := D.minimalPrimes \ {m}
  have hf : S.Finite := D.finite_minimalPrimes_of_isNoetherianRing.diff
  have hn : ∀ p ∈ S, ¬ p ≤ m := by
    intro p hp hle
    exact hp.2 (le_antisymm hle (hm.2 hp.1.1 hle))
  obtain ⟨v,hv,hvp⟩ := outside hf hn
  have hu : Ideal.span {v} * m ≤ (Ideal.span ({h^2} : Set R)).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf (fun p hp => ?_)
    haveI : p.IsPrime := hp.2
    have hh : h ∈ p := hp.2.mem_of_pow_mem 2 (p.span_singleton_le_iff_mem.mp hp.1)
    obtain ⟨q,hq,hqp⟩ := Ideal.exists_minimalPrimes_le (p.span_singleton_le_iff_mem.mpr hh)
    by_cases he : q = m
    · exact Ideal.mul_le_left.trans (he ▸ hqp)
    · have hvq : v ∈ q := hvp q ⟨hq,he⟩
      exact Ideal.mul_le_right.trans ((q.span_singleton_le_iff_mem.mpr hvq).trans hqp)
  obtain ⟨n,hl⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hu (IsNoetherian.noetherian _)
  have hb := (Ideal.pow_le_pow_right (Nat.le_succ n)).trans hl
  rw [mul_pow,Ideal.span_singleton_pow] at hb
  refine ⟨n+1,v^(n+1),Nat.succ_ne_zero _,fun ht =>
    hv ((show m.IsPrime by infer_instance).mem_of_pow_mem _ ht),fun x hx => ?_⟩
  exact Ideal.mem_span_singleton.mp (hb (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) hx))

end Orbit.Slice
