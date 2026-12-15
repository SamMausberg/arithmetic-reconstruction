import Arithmetic.Rank.Comparisons.RankHomReduction
import Arithmetic.Rank.Fields.RankPrimeBaseline

/-!
A single integral pair of binary triples realizes any co-enumerable
set of prime indices as its Hom-order locus. Its characteristic-zero
order always holds, even when order fails in every prime characteristic.
-/
namespace RankHom
open RankUniversal RankUniversal.Calendar RankUniversal.Graphs.Strict
noncomputable section

theorem low_order {ι κ : Type} [Fintype ι] (p : Schedule ι)
    (K : Type*) [Field K] {m : ℕ} [CharP K m] {q : Machine κ} {f : ι → κ}
    (r : p.Tracks m q f) {s : Graphs.GraphInput}
    (hs : ∀ n, RankGap.Graph922.rankSet K (Calendar.graph (flip p)) n =
      RankGap.Graph922.rankSet K (Graphs.graph s) n) :
    Dominates K (Render.compile (lowTest p s)) ↔ q.value = 1/3 := by
  rw [Render.compiled,lowTest,Below,not_lt]
  dsimp only
  rw [routed (flip p) K hs,Calendar.value (flip_tracks r) K]
  push_cast
  constructor
  · intro h
    linarith only [h,flip_value q,q.value_top]
  · intro h
    linarith only [h,flip_value q]

universe u

theorem primes {P : ℕ → Prop} (hp : REPred P) :
    ∃ s : Code, (∀ (K : Type u) [Field K] [CharP K 0], Dominates K s) ∧
      ∀ n (K : Type u) [Field K] [CharP K (prime n)], Dominates K s ↔ ¬P n := by
  obtain ⟨b,hb⟩ := watches hp
  let p := watch b
  obtain ⟨s,hs⟩ := Graphs.represents.{u} (Calendar.graph (flip p))
  refine ⟨Render.compile (lowTest p s),?_,?_⟩
  · intro K _ _
    exact (low_order p K (watch_idle b) (hs K)).mpr (idle_top b)
  · intro n K _ _
    exact (low_order p K (watch_prime b n) (hs K)).trans (hb n)

theorem arithmetic :
    ∃ s : Code, (∀ (K : Type u) [Field K] [CharP K 0], Dominates K s) ∧
      ∀ n (K : Type u) [Field K] [CharP K (prime n)], ¬Dominates K s := by
  have hp : PrimrecPred (fun _ : ℕ => True) :=
    (Primrec.eq.comp (Primrec.const (0:ℕ)) (Primrec.const 0)).of_eq (by simp)
  obtain ⟨s,h,h'⟩ := primes.{u} hp.computablePred.to_re
  exact ⟨s,h,fun n K _ _ hd => (h' n K).mp hd trivial⟩

end
end RankHom
