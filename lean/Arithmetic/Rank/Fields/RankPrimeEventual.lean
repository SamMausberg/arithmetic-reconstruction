import Arithmetic.Rank.Decidability.RankStrictDefect

/-!
A strict inequality between the fractional value and a rational
threshold has a finite witness at every sufficiently large block size.
-/
namespace RankUniversal.Graphs.Strict
open RankGap.Graph922 RankGap.Profiles

theorem strict_eventually (K : Type*) [Field K] (x : Input) (h : Below K x) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, WitnessAt K x n := by
  obtain ⟨k,hk,r,hr,he⟩ := (below_iff K x).mp h
  let a := x.2.1
  let b := x.2.2
  let M := b * (Fintype.card (Fin x.1.1) * k)
  let G := graph x.1
  have hx : b * least K G k < a*k :=
    (Nat.mul_le_mul_left b ((minimum K G k).2 hr)).trans_lt he
  refine ⟨(M+1)*k,Nat.mul_pos (Nat.succ_pos _) hk,fun n hn => ?_⟩
  let i := n/k
  let j := n%k
  have hi : M+1 ≤ i := (Nat.le_div_iff_mul_le hk).mpr hn
  have hj : j < k := Nat.mod_lt _ hk
  have hu : k*i + j = n := Nat.div_add_mod n k
  have hg : b * least K G j ≤ M := by
    obtain ⟨w,hw,hc⟩ := rank_nonempty K G j
    exact Nat.mul_le_mul_left _ (((minimum K G j).2 hw).trans
      (hc.trans (Nat.mul_le_mul_left _ hj.le)))
  have hh := ((subadd K G).2 (k*i) j).trans
    (Nat.add_le_add_right ((subadd K G).multiple k i) _)
  rw [hu] at hh
  refine ⟨_,(minimum K G n).1,(Nat.mul_le_mul_left b hh).trans_lt ?_⟩
  have ht : b * (least K G k * i) + i ≤ a * (k*i) := by
    simpa only [Nat.succ_mul,Nat.mul_assoc] using Nat.mul_le_mul_right i hx
  change b * _ < a*n
  rw [Nat.mul_add,←hu,Nat.mul_add]
  omega

theorem exact_eventually (K : Type*) [Field K] (x : Input) (h : Below K x) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, IsLeast (rankSet K (graph (three x)) n) (3*n) := by
  obtain ⟨N,hN,hh⟩ := strict_eventually K x h
  refine ⟨N,hN,fun n hn => ?_⟩
  simpa only [if_pos (hh n hn),Nat.add_zero] using profile_three K x (hN.trans_le hn)

end RankUniversal.Graphs.Strict
