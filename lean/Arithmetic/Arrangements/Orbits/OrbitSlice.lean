import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Noetherian.Nilpotent

/-!
Cutting down a pointed affine domain to a quotient on which the point
is a minimal prime over the chosen denominator.
-/
noncomputable section
namespace Orbit.Slice
variable {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
  (m : Ideal R) [m.IsPrime] (h : R)

omit [m.IsPrime] in
theorem maximal_avoid (hn : h ≠ 0) :
    ∃ p : Ideal R, p.IsPrime ∧ p ≤ m ∧ h ∉ p ∧
      ∀ q : Ideal R, q.IsPrime → q ≤ m → p < q → h ∈ q := by
  let S := {p : Ideal R | p.IsPrime ∧ p ≤ m ∧ h ∉ p}
  have hw : WellFounded ((· > ·) : Ideal R → Ideal R → Prop) :=
    IsNoetherian.wf (inferInstance : IsNoetherian R R)
  have hne : S.Nonempty := ⟨⊥,Ideal.bot_prime,bot_le,fun hc => hn (Ideal.mem_bot.mp hc)⟩
  obtain ⟨p,hp,hmax⟩ := hw.has_min S hne
  exact ⟨p,hp.1,hp.2.1,hp.2.2,fun q hq hle hlt =>
    by_contra fun hnot => hmax q ⟨hq,hle,hnot⟩ hlt⟩

omit [IsNoetherianRing R] in
theorem low {p : Ideal R} [p.IsPrime] (hp : p.height ≤ 1)
    {q : Ideal R} [q.IsPrime] (hlt : q < p) : q = ⊥ := by
  by_contra hn
  have hv : p.height ≤ (↑(1:ℕ) : ℕ∞) := hp
  have hq := Ideal.height_le_iff.mp hv q inferInstance hlt
  have hz : q.height ≤ (↑(0:ℕ) : ℕ∞) := by
    apply Order.le_of_lt_add_one
    exact hq
  have ht := Ideal.height_le_iff.mp hz ⊥ Ideal.bot_prime (bot_lt_iff_ne_bot.mpr hn)
  exact (not_lt_of_ge (zero_le _)) ht

theorem minimal (hn : h ≠ 0) (hm : h ∈ m)
    (thin : ∀ p : Ideal R, p.IsPrime → p ≤ m → p ≠ ⊥ → h ∈ p) :
    m ∈ (Ideal.span {h}).minimalPrimes := by
  classical
  let D := Ideal.span ({h} : Set R)
  have hf := D.finite_minimalPrimes_of_isNoetherianRing
  by_contra bad
  have no : ¬(m : Set R) ⊆ ⋃ q ∈ hf.toFinset, (q : Set R) := by
    refine (Ideal.subset_union_prime ⊥ ⊥ ?_).not.mpr ?_
    · intro q hq _ _
      exact (hf.mem_toFinset.mp hq).1.1
    · rintro ⟨q,hq,hle⟩
      have hmin := hf.mem_toFinset.mp hq
      have eq : q = m := le_antisymm (hmin.2 ⟨inferInstance,(m.span_singleton_le_iff_mem).mpr hm⟩ hle) hle
      exact bad (eq ▸ hmin)
  simp_rw [Set.not_subset,Set.mem_iUnion,not_exists,Set.Finite.mem_toFinset] at no
  obtain ⟨x,hx,hout⟩ := no
  have hx0 : x ≠ 0 := by
    obtain ⟨q,hq,_⟩ := Ideal.exists_minimalPrimes_le (m.span_singleton_le_iff_mem.mpr hm)
    rintro rfl
    exact hout q hq (q.zero_mem)
  obtain ⟨p,hp,hpm⟩ := Ideal.exists_minimalPrimes_le (m.span_singleton_le_iff_mem.mpr hx)
  haveI := hp.1.1
  have xp : x ∈ p := p.span_singleton_le_iff_mem.mp hp.1.2
  have hp0 : p ≠ ⊥ := by rintro rfl; exact hx0 (Ideal.mem_bot.mp xp)
  have hv := thin p hp.1.1 hpm hp0
  obtain ⟨q,hq,hqp⟩ := Ideal.exists_minimalPrimes_le (p.span_singleton_le_iff_mem.mpr hv)
  haveI := hq.1.1
  have ht : q < p := lt_of_le_of_ne hqp fun e => hout q hq (e.symm ▸ xp)
  have hzero := low
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {x}) p hp) ht
  exact hn (Ideal.mem_bot.mp (hzero ▸ q.span_singleton_le_iff_mem.mp hq.1.2))

end Orbit.Slice
