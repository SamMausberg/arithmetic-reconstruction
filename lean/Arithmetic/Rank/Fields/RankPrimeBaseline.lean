import Arithmetic.Rank.Fields.RankPrimeWatch
import Arithmetic.Rank.Fields.RankPrimeEventual
import Arithmetic.Rank.Fields.RankPrimeUpper
import Arithmetic.Rank.Decidability.RankStrictRaw

/-!
Every recursively enumerable subset of the prime indices is the
attainment set of one graph which always has value three and finite
minimum ranks 3n or 3n+1. A second graph has value strictly greater
than three exactly there, with 3n never attained at any positive size.
-/
namespace RankUniversal.Calendar
open RankGap.Graph922 (rankSet fractionalHaemers ratios)
open Graphs.Strict
noncomputable section

structure Baseline (K : Type*) [Field K] (s t : Graphs.GraphInput) (H : Prop) : Prop where
  constant : fractionalHaemers K (Graphs.graph s) = 3
  attained : fractionalHaemers K (Graphs.graph s) ∈ ratios K (Graphs.graph s) ↔ H
  profile : ∀ n, 0 < n → ∃ i ≤ 1, IsLeast (rankSet K (Graphs.graph s) n) (3*n+i)
  eventual : H → ∃ N, 0 < N ∧ ∀ n ≥ N, IsLeast (rankSet K (Graphs.graph s) n) (3*n)
  absent : ¬H → ∀ n, 0 < n → IsLeast (rankSet K (Graphs.graph s) n) (3*n+1)
  above : 3 < fractionalHaemers K (Graphs.graph t) ↔ H
  equal : fractionalHaemers K (Graphs.graph t) = 3 ↔ ¬H
  strict : ∀ n, 0 < n → ∀ r ∈ rankSet K (Graphs.graph t) n, 3*n < r

theorem bridge (K : Type*) [Field K] {x y : Input} {H : Prop} (hx : Below K x ↔ H)
    (ht : 0 ≤ gap K y) (hy : gap K y = 0 ↔ ¬H) : Baseline K (three x) (raw y) H := by
  refine ⟨value_three K x,?_,?_,fun h => exact_eventually K x (hx.mpr h),?_,?_,?_,?_⟩
  · exact (at_constant K (value_three K x)).symm.trans ((below_three K x).symm.trans hx)
  · intro n hn
    exact ⟨_,by split <;> decide,profile_three K x hn⟩
  · intro h n hn
    have hh : ¬ WitnessAt K x n := fun hw => h (hx.mp ((below_iff K x).mpr ⟨n,hn,hw⟩))
    simpa only [if_neg hh] using profile_three K x hn
  · rw [raw_above,←sub_pos,←not_le]
    change ¬gap K y ≤ 0 ↔ _
    rw [show gap K y ≤ 0 ↔ gap K y = 0 from ⟨fun h => le_antisymm h ht,Eq.le⟩,hy,not_not]
  · rw [raw_three,←sub_nonpos]
    change gap K y ≤ 0 ↔ _
    rw [show gap K y ≤ 0 ↔ gap K y = 0 from ⟨fun h => le_antisymm h ht,Eq.le⟩,hy]
  · intro n hn r hr
    by_contra! hh
    have hl : 3*n ≤ r := by
      rw [raw,Graphs.Three.raw_rank] at hr
      exact RankGap.Ternary.Raw.bounded _ _ hr
    have hm : 3*n ∈ rankSet K (Graphs.graph (raw y)) n := le_antisymm hh hl ▸ hr
    rw [raw,Graphs.Three.raw_membership] at hm
    have hs := (below_equations K y).mpr ⟨n,hn,hm⟩
    exact ht.not_gt (sub_neg.mpr hs)

variable {ι κ : Type} [Fintype ι] (p : Schedule ι)

def lowTest (s : Graphs.GraphInput) : Input := (s,4*offset (flip p)+3,4)
def highTest (t : Graphs.GraphInput) : Input := (t,3*offset p+2,3)

theorem routed (K : Type*) [Field K] {s : Graphs.GraphInput}
    (he : ∀ n, rankSet K (graph p) n = rankSet K (Graphs.graph s) n) :
    fractionalHaemers K (Graphs.graph s) = fractionalHaemers K (graph p) := by
  have h : ratios K (graph p) = ratios K (Graphs.graph s) := by
    ext y
    simp only [ratios,Set.mem_setOf_eq,he]
  exact congrArg sInf h.symm

theorem projected (K : Type*) [Field K] {m : ℕ} [CharP K m]
    {q : Machine κ} {f : ι → κ} (r : p.Tracks m q f)
    {s t : Graphs.GraphInput}
    (hs : ∀ n, rankSet K (graph (flip p)) n = rankSet K (Graphs.graph s) n)
    (ht : ∀ n, rankSet K (graph p) n = rankSet K (Graphs.graph t) n)
    {H : Prop} (hh : q.value = 1/3 ↔ ¬H) :
    Baseline K (three (lowTest p s)) (raw (highTest p t)) H := by
  have hg : gap K (highTest p t) = 1-3*q.value := by
    unfold gap highTest
    dsimp only
    rw [routed p K ht,Calendar.value r K]
    push_cast
    ring
  apply bridge
  · unfold Below lowTest
    dsimp only
    rw [routed (flip p) K hs,Calendar.value (flip_tracks r) K]
    push_cast
    constructor
    · intro h
      by_contra hn
      linarith only [hh.mpr hn,h,flip_value q]
    · intro h
      have he := lt_of_le_of_ne q.value_top (mt hh.mp (not_not.mpr h))
      linarith only [he,flip_value q]
  · rw [hg]
    linarith only [q.value_top]
  · rw [hg,←hh]
    constructor <;> intro h <;> linarith only [h]

universe u

theorem baseline {P : ℕ → Prop} (hp : REPred P) :
    ∃ s t, (∀ (K : Type u) [Field K] [CharP K 0], Baseline K s t False) ∧
      ∀ n (K : Type u) [Field K] [CharP K (prime n)], Baseline K s t (P n) := by
  obtain ⟨b,hb⟩ := watches hp
  let p := watch b
  obtain ⟨s,hs⟩ := Graphs.represents.{u} (graph (flip p))
  obtain ⟨t,ht⟩ := Graphs.represents.{u} (graph p)
  refine ⟨three (lowTest p s),raw (highTest p t),?_,?_⟩
  · intro K _ _
    exact projected p K (watch_idle b) (hs K) (ht K)
      ⟨fun _ => not_false,fun _ => idle_top b⟩
  · intro n K _ _
    exact projected p K (watch_prime b n) (hs K) (ht K) (hb n)

end
end RankUniversal.Calendar
