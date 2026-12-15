import Arithmetic.Rank.Decidability.RankStrictRead
import Arithmetic.Rank.Decidability.RankStrictRaw
import Arithmetic.Rank.Decidability.RankStrictPairUpper

/-!
Testing equality with three is co-r.e.-hard even for graphs whose
every fitting rank is strictly greater than 3N at positive size N.
Combining this with the fixed obstruction gives the same lower bound
for comparison and equality of two arbitrary graph values.
-/
universe u
namespace RankUniversal.Graphs.Strict
open RankGap.Graph922 Postfix Primrec
noncomputable section

def monitored (d : Box Unit) (e : ℕ) : Input :=
  let s := (Block.monitor d).instanceData e
  (Graphs.produce s,3*Graphs.base s+2,3)

def watched (d : Box Unit) (e : ℕ) := raw (monitored d e)

theorem monitored_prim (d : Box Unit) : Primrec (monitored d) :=
  (produce_prim.comp (Block.monitor d).instance_prim).pair
    ((nat_add.comp (nat_mul.comp (const 3)
      (base_prim.comp (Block.monitor d).instance_prim)) (const 2)).pair (const 3))

theorem watched_prim (d : Box Unit) : Primrec (watched d) :=
  raw_prim.comp (monitored_prim d)

variable (K : Type*) [Field K] {d : Box Unit} (e : ℕ)

def IsThree (s : GraphInput) := val K s = 3
def AboveThree (s : GraphInput) := 3 < val K s

theorem monitored_gap (d : Box Unit) :
    gap K (monitored d e) = 1-3*(d.monitor e).value := by
  have hl : IsGLB (NCPoly.costs K (matrix ((Block.monitor d).instanceData e)))
      (1-(d.monitor e).value) := by
    rw [watch_costs]
    exact (d.monitor e).glb K
  unfold gap monitored
  dsimp only
  rw [(effective K).glb _ hl]
  push_cast
  ring

theorem monitored_nonneg (d : Box Unit) : 0 ≤ gap K (monitored d e) := by
  rw [monitored_gap]
  linarith only [(d.monitor e).value_top]

theorem watched_iff (hd : d.DetectsDivergence) : IsThree K (watched d e) ↔ ¬Halt e := by
  change fractionalHaemers K (graph (raw (monitored d e))) = 3 ↔ _
  rw [raw_three,←sub_nonpos]
  change gap K (monitored d e) ≤ 0 ↔ _
  rw [monitored_gap,←hd e]
  constructor <;> intro h <;> linarith only [h,(d.monitor e).value_top]

theorem watched_above (hd : d.DetectsDivergence) : AboveThree K (watched d e) ↔ Halt e := by
  change 3 < fractionalHaemers K (graph (raw (monitored d e))) ↔ _
  rw [raw_above,←sub_pos]
  change 0 < gap K (monitored d e) ↔ _
  rw [monitored_gap]
  have he := hd e
  constructor
  · intro h
    by_contra hn
    linarith only [h,he.mpr hn]
  · intro h
    have hl := lt_of_le_of_ne (d.monitor e).value_top (mt he.mp (not_not.mpr h))
    linarith only [hl]

theorem missed (d : Box Unit) {n : ℕ} (hn : 0 < n) {r : ℕ}
    (hr : r ∈ rankSet K (graph (watched d e)) n) : 3*n < r := by
  by_contra! ht
  let x := monitored d e
  have hl : 3*n ≤ r := by
    rw [watched,raw,Three.raw_rank] at hr
    exact RankGap.Ternary.Raw.bounded _ _ hr
  have hm : 3*n ∈ rankSet K (graph (raw x)) n := le_antisymm ht hl ▸ hr
  rw [raw,Three.raw_membership] at hm
  have hs := (below_equations K x).mpr ⟨n,hn,hm⟩
  exact (monitored_nonneg K e d).not_gt (sub_neg.mpr hs)

theorem divergent_family :
    ∃ f : ℕ → GraphInput, Primrec f ∧ ∀ (K : Type u) [Field K], ∀ e,
      (IsThree K (f e) ↔ ¬ Halt e) ∧ (AboveThree K (f e) ↔ Halt e) ∧
      ∀ n, 0 < n → ∀ r ∈ rankSet K (graph (f e)) n, 3*n < r := by
  obtain ⟨d,hd⟩ := Search.monitor_exists
  exact ⟨watched d,watched_prim d,fun K _ e =>
    ⟨watched_iff K e hd,watched_above K e hd,fun _ hn _ hr => missed K e d hn hr⟩⟩

theorem divergence_reduces : (fun e => ¬Halt e) ≤₀ IsThree K := by
  obtain ⟨d,hd⟩ := Search.monitor_exists
  exact ⟨watched d,(watched_prim d).to_comp,fun e => (watched_iff K e hd).symm⟩

theorem equality_lower : (fun e => ¬Halt e) ≤₀ Equal K := by
  have he : val K obstruction = 3 :=
    RankGap.Ternary.rate_three (graph obstruction) K
      (fun n hn r hr => (Nat.le_succ _).trans ((obstruction_profile K hn).2 hr))
      (fun n hn => ⟨_,(obstruction_profile K hn).1,le_rfl⟩)
  exact (divergence_reduces K).trans
    ⟨fun s => (s,obstruction),(Primrec.id.pair (const obstruction)).to_comp,
      fun s => by change val K s = 3 ↔ val K s = val K obstruction; rw [he]⟩

theorem order_lower : (fun e => ¬Halt e) ≤₀ Order K :=
  (equality_lower K).trans (equality_to_order K)

theorem three_not_re : ¬REPred (IsThree K) :=
  fun h => halt_not_co_re (re_reduces (divergence_reduces K) h)

theorem equality_not_re : ¬REPred (Equal K) :=
  fun h => halt_not_co_re (re_reduces (equality_lower K) h)

theorem order_not_re : ¬REPred (Order K) :=
  fun h => halt_not_co_re (re_reduces (order_lower K) h)

end
end RankUniversal.Graphs.Strict
