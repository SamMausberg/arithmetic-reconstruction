import Arithmetic.Arrangements.ExactSequences.VirtualDiagonal
import Arithmetic.Rank.Comparisons.RankHomReduction

/-!
The same pair of binary triples works in every characteristic.
No positive multiple can have a stable exact sequence, even if
one may choose the field separately to build the certificate.
-/
noncomputable section
namespace Virtual
open RankUniversal RankHom
universe u v

theorem negative (e : ℕ) : Somewhere (RankHom.reduce e) → ¬Halt e := by
  rintro ⟨K,_,h⟩
  exact (reduce_iff K e).mp h

theorem positive (e : ℕ) (h : ¬Halt e) : Uniform.{u} (RankHom.reduce e) :=
  fun K _ => (reduce_iff K e).mpr h

theorem incompleteness {P : RankHom.Code → Prop} (hp : REPred P)
    (hs : ∀ s, P s → Somewhere s) :
    ∃ e, ¬Halt e ∧ Uniform.{u} (RankHom.reduce e) ∧ ¬P (RankHom.reduce e) :=
  diagonal reduce_prim.to_comp negative positive hp hs

theorem all_fields : ∃ s, Uniform.{u} s ∧ ¬Seen s ∧ Excluded.{v} s :=
  separation reduce_prim.to_comp negative positive

theorem binary_counterexample :
    ∃ (n : ℕ) (M N : Support), ∀ (K : Type u) [Field K],
      Order (RankHom.cast K (decode n M)) (RankHom.cast K (decode n N)) ∧
      ¬Stable K (n,M,N) := by
  obtain ⟨⟨n,M,N⟩,ho,_,he⟩ := all_fields.{u,u}
  exact ⟨n,M,N,fun K _ => ⟨ho K,he K⟩⟩

end Virtual
