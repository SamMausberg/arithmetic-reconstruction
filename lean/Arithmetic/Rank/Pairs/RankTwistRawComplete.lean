import Arithmetic.Rank.Pairs.RankTwistRawUpper

/-!
Five labeled binary frames with every pair complementary, tested only
against other pairwise complementary frames. The two positive inputs
in the reduction satisfy the promise simultaneously over all fields.
-/
namespace RankStar.Raw
open RankHom RankUniversal RankUniversal.Calendar Filter

noncomputable def hard (e : ℕ) := compile (reduce e)

theorem hard_prim : Primrec hard := compile_primitive.comp reduce_prim

theorem promised (e : ℕ) (K : Type) [Field K] : Valid K (hard e) := valid _ _

theorem hard_iff (e : ℕ) (K : Type) [Field K] : Good K (hard e) ↔ ¬Halt e :=
  (transfer K _).trans (reduce_iff K _)

theorem complete (K : Type) [Field K] : CompleteRE (fun s => ¬Good K s) := by
  refine ⟨upper K,fun _ h => (reduces_halt h).trans ⟨hard,hard_prim.to_comp,?_⟩⟩
  intro e
  exact not_not.symm.trans (not_congr (hard_iff e K)).symm

theorem universal_complete : CompleteRE (fun s => ¬Universal s) := by
  refine ⟨universal_upper,fun _ h => (reduces_halt h).trans ⟨hard,hard_prim.to_comp,?_⟩⟩
  intro e
  have he : Universal (hard e) ↔ ¬Halt e :=
    ⟨fun hh => (hard_iff _ ℚ).mp (hh ℚ),fun hh K _ => (hard_iff _ K).mpr hh⟩
  exact not_not.symm.trans (not_congr he).symm

theorem classification (P : ℕ → Prop) (Q : Prop) :
    (∃ s : Code, (∀ (K : Type) [Field K], Valid K s) ∧
      (∀ n, Good (FieldAt n) s ↔ P n) ∧ (Good ℚ s ↔ Q)) ↔
    (REPred (fun n => ¬P n) ∧ (¬Q → ∀ᶠ n in atTop, ¬P n)) := by
  constructor
  · rintro ⟨s,_,hs,h₀⟩
    refine ⟨(prime_upper s).of_eq (fun n => not_congr (hs n)),fun h => ?_⟩
    filter_upwards [spreads ((not_congr h₀).mpr h)] with n hn
    exact (not_congr (hs n)).mp hn
  · intro h
    obtain ⟨s,hs,h₀⟩ := (RankHom.classification P Q).mpr h
    exact ⟨compile s,fun _ _ => valid _ _,fun n => (transfer _ s).trans (hs n),
      (transfer _ s).trans h₀⟩

end RankStar.Raw
