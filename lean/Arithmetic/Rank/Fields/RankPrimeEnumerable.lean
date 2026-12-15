import Arithmetic.Rank.Fields.RankPrimeBaseline

/-!
Exact classification at a fixed rational baseline. The same r.e.
subsets are the characteristics in which an individual finite matrix
of polynomial equations has a solution of positive size.
-/
namespace RankUniversal.Calendar
open RankGap.Graph922 (rankSet fractionalHaemers ratios)
open Graphs.Strict Primrec Postfix
noncomputable section

theorem solvable_re (s : Instance) :
    REPred (fun n => Solvable (FieldAt n) s) := by
  have h : PrimrecPred (fun z : ℕ × Witness =>
      Valid (prime z.1) s z.2 ∧ z.2.2.1 = 0) :=
    (Variable.vvalid (prime_prim.comp fst) (const s) snd).and
      (Primrec.eq.comp (fst.comp (snd.comp snd)) (const 0))
  apply (re_exists h).of_eq
  intro n
  rw [zero_certificate,ringChar.eq (FieldAt n) (prime n)]

theorem low_re (s : Graphs.GraphInput) :
    REPred (fun n => Low (FieldAt n) s) :=
  (solvable_re (system s 3)).of_eq (fun _ => (low_iff _ _).symm)

theorem constant_re (s : Graphs.GraphInput)
    (h : ∀ n, fractionalHaemers (FieldAt n) (Graphs.graph s) = 3) :
    REPred (Attained (Graphs.graph s)) :=
  (low_re s).of_eq (fun n => at_constant _ (h n))

universe u

theorem baseline_all {P : ℕ → Prop} (hp : REPred P) :
    ∃ s t, ∀ (K : Type u) [Field K],
      Baseline K s t (∃ n, ringChar K = prime n ∧ P n) := by
  obtain ⟨s,t,h₀,h⟩ := baseline.{u} hp
  refine ⟨s,t,fun K _ => ?_⟩
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hm|hm
  · let n := index (ringChar K)
    have he : ringChar K = prime n := (prime_index hm).symm
    haveI : CharP K (prime n) := by rw [←he]; infer_instance
    have hh : (∃ a, ringChar K = prime a ∧ P a) ↔ P n := by
      constructor
      · rintro ⟨a,ha,ha'⟩
        have hi : n = a := by rw [show n = index (ringChar K) from rfl,ha,index_prime]
        rwa [hi]
      · exact fun ha => ⟨n,he,ha⟩
    rw [hh]
    exact h n K
  · haveI : CharP K 0 := by rw [←hm]; infer_instance
    have hh : ¬ (∃ a, ringChar K = prime a ∧ P a) := by
      rintro ⟨a,ha,_⟩
      exact (prime_prime a).ne_zero (ha.symm.trans hm)
    rw [iff_false_intro hh]
    exact h₀ K

theorem constant_classification (P : ℕ → Prop) :
    REPred P ↔ ∃ s : Graphs.GraphInput,
      (∀ (K : Type) [Field K], fractionalHaemers K (Graphs.graph s) = 3) ∧
      Attained (Graphs.graph s) = P := by
  constructor
  · intro hp
    obtain ⟨s,t,h⟩ := baseline_all.{0} hp
    refine ⟨s,fun K _ => (h K).constant,?_⟩
    funext n
    apply propext
    rw [Attained,(h (FieldAt n)).attained,ringChar.eq (FieldAt n) (prime n)]
    constructor
    · rintro ⟨a,ha,hp⟩
      have he : n = a := by simpa only [index_prime] using congrArg index ha
      rwa [he]
    · exact fun hn => ⟨n,rfl,hn⟩
  · rintro ⟨s,h,rfl⟩
    exact constant_re s (fun n => h (FieldAt n))

theorem equation_classification (P : ℕ → Prop) :
    REPred P ↔ ∃ s : Instance, ∀ n, Solvable (FieldAt n) s ↔ P n := by
  constructor
  · intro hp
    obtain ⟨s,h,rfl⟩ := (constant_classification P).mp hp
    exact ⟨system s 3,fun n => (low_iff _ _).symm.trans (at_constant _ (h _))⟩
  · rintro ⟨s,h⟩
    exact (solvable_re s).of_eq h

end
end RankUniversal.Calendar
