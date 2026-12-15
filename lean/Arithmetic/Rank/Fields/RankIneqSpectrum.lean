import Arithmetic.Rank.Fields.RankIneqGroup

/-! Exact characteristic spectra of universal polynomial inequalities,
binary pairs and signed integral modular representations. -/
namespace RankIneq
open RankUniversal RankUniversal.Calendar Filter
noncomputable section

def Spectrum (P : ℕ → Prop) (Q : Prop) :=
  REPred (fun n => ¬P n) ∧ (¬Q → ∀ᶠ n in atTop, ¬P n)

theorem classification (P : ℕ → Prop) (Q : Prop) :
    (∃ s : Input, (∀ n, Holds (FieldAt n) s ↔ P n) ∧ (Holds ℚ s ↔ Q)) ↔ Spectrum P Q := by
  constructor
  · rintro ⟨s,hs,h₀⟩
    refine ⟨(prime_upper s).of_eq (fun n => not_congr (hs n)),fun h => ?_⟩
    filter_upwards [spreads ((not_congr h₀).mpr h)] with n hn
    exact (not_congr (hs n)).mp hn
  · intro h
    obtain ⟨s,hs,h₀⟩ := (RankHom.classification P Q).mpr h
    exact ⟨Triples.binary s,fun n => (Triples.binary_spec _ s).trans (hs n),
      (Triples.binary_spec ℚ s).trans h₀⟩

namespace Pairs
open Triples Display

theorem same_characteristic (s : Signed) (K L : Type) [Field K] [Field L] (m : ℕ)
    [CharP K m] [CharP L m] : Ordered K s ↔ Ordered L s := by
  rw [← equivalent,← equivalent]
  exact RankIneq.char_only (p := m) _

theorem necessary (s : Signed) (P : ℕ → Prop) (Q : Prop)
    (hs : ∀ n, Ordered (FieldAt n) s ↔ P n) (h₀ : Ordered ℚ s ↔ Q) :
    Spectrum P Q :=
  (classification P Q).mp ⟨comparison s,fun n => (equivalent _ s).trans (hs n),
    (equivalent ℚ s).trans h₀⟩

theorem binary_classification (P : ℕ → Prop) (Q : Prop) :
    (∃ s : Signed, Binary s ∧ (∀ n, Tested (FieldAt n) s ↔ P n) ∧
      (Tested ℚ s ↔ Q)) ↔ Spectrum P Q := by
  simp only [tests]
  constructor
  · rintro ⟨s,_,hs,h₀⟩
    exact necessary s P Q hs h₀
  · intro h
    obtain ⟨s,hs,h₀⟩ := (RankHom.classification P Q).mpr h
    exact ⟨loops s,binary_loops s,fun n => (loop_order _ s).trans (hs n),
      (loop_order ℚ s).trans h₀⟩

theorem group_classification (P : ℕ → Prop) (Q : Prop) :
    (∃ s : Signed, (∀ (K : Type) [Field K], Modular K s) ∧
      (∀ n, GroupOrder (FieldAt n) s ↔ P n) ∧
      (GroupOrder ℚ s ↔ Q)) ↔ Spectrum P Q := by
  constructor
  · rintro ⟨s,hm,hs,h₀⟩
    exact necessary s P Q (fun n => (group_iff _ (hm _)).symm.trans (hs n))
      ((group_iff _ (hm _)).symm.trans h₀)
  · intro h
    obtain ⟨s,hs,h₀⟩ := (RankHom.classification P Q).mpr h
    exact ⟨group s,fun K _ => modular_group K s,
      fun n => (group_reduction _ s).trans (hs n),(group_reduction ℚ s).trans h₀⟩

end Pairs
end
end RankIneq
