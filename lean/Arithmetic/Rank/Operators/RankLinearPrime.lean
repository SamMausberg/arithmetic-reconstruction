import Arithmetic.Rank.Operators.RankLinearProfile
import Arithmetic.Rank.Fields.RankPrimeReverse

/-!
One fixed selector realizes an arbitrary second-level predicate across
prime characteristics and an independent bit in characteristic zero.
-/
namespace RankLinear
open RankUniversal RankUniversal.Postfix RankGap.Graph922
noncomputable section

structure Signal (A : ℕ → Set ℝ) (P : Prop) : Prop where
  attained : delta A ∈ allLevels A ↔ P
  rational : RationalValue (delta A) ↔ P
  algebraic : IsAlgebraic ℤ (delta A) ↔ P
  exceptional : Liouville (delta A) ↔ ¬ P

theorem Realizes.signal {α K : Type*} [Fintype α] [Field K] {G : SimpleGraph α}
    {A : ℕ → Set ℝ} (h : Realizes K G A) {x : ℝ} {P : Prop}
    (p : Calendar.Profile K G x P) : Signal A P := by
  have h₁ : delta A ∈ allLevels A ↔ P := by rw [h.attainment,p.value,p.attained]
  have h₂ (hp : P) : RationalValue (delta A) := by
    obtain ⟨d,hd,r,_,he⟩ := p.attained.mpr hp
    rw [h.value,p.value,he]
    refine ⟨cost α*d+r,d,hd,?_⟩
    push_cast
    rw [add_div,mul_div_cancel_right₀ _ (by positivity)]
  have h₃ (hp : ¬P) : Liouville (delta A) := by
    rw [h.value,p.value]
    simpa using Calendar.liouville_shift (cost α)
      (Calendar.liouville_shift 0 (p.exceptional.mpr hp))
  have h₄ (ha : IsAlgebraic ℤ (delta A)) : P :=
    Classical.byContradiction (fun hp => (h₃ hp).transcendental ha)
  exact ⟨h₁,⟨fun q => h₄ q.algebraic,h₂⟩,⟨h₄,fun hp => (h₂ hp).algebraic⟩,
    ⟨fun q hp => q.transcendental (h₂ hp).algebraic,h₃⟩⟩

universe u

theorem simultaneous {P : ℕ → Prop} (h : SigmaTwo P) (Q : Prop) :
    ∃ (n : ℕ) (F : Selector (Index (Fin n)) (Out (Fin n))),
      (∀ (K : Type u) [Field K] [CharP K 0], Signal (level K F) Q) ∧
      (∀ i (K : Type u) [Field K] [CharP K (Calendar.prime i)], Signal (level K F) (P i)) := by
  by_cases hq : Q
  · obtain ⟨s,x,c,hs⟩ := Calendar.reverse.{u} h
    refine ⟨s.1,build (Graphs.graph s),?_,fun i K _ _ =>
      (builds K _).signal (hs.at_prime i K)⟩
    intro K _ _
    rw [iff_true_intro hq]
    exact (builds K _).signal (hs.at_zero K)
  · obtain ⟨s,x,y,hs⟩ := Calendar.realize.{u} h
    refine ⟨s.1,build (Graphs.graph s),?_,fun i K _ _ =>
      (builds K _).signal (hs.at_prime i K)⟩
    intro K _ _
    rw [iff_false_intro hq]
    exact (builds K _).signal (hs.at_zero K)


end
end RankLinear
