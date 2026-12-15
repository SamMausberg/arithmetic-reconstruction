import Arithmetic.Rank.Fields.RankPrimeUpper
import Arithmetic.Rank.Decidability.RankGraphGrowth

/-!
The single graph can have finite-attainment denominators outrunning
every limit-computable bound on its prime input.
-/
namespace RankUniversal.Calendar
open Primrec RankGap.Graph922
noncomputable section
variable {d : Box Unit} {b : ℕ → ℕ}

theorem Selects.exceeds (hd : Selects d NonTotal) (hb : LimitComputable b) :
    ∃ e j, NonTotal e ∧ b e < j ∧ (positive d (prime e)).emit j = 1 := by
  by_contra! h
  obtain ⟨g,hg,hb⟩ := hb
  apply nonTotal_strict
  let j (m : ℕ) := (Nat.unpair m).1
  let t (m : ℕ) := (Nat.unpair m).2
  refine ⟨fun z => g z.1.1 (t z.1.2 + z.2) < j z.1.2 ∧
    (positive d (prime z.1.1)).emit (j z.1.2) = 1,?_,?_⟩
  · have hh : PrimrecPred (fun z : ℕ × ℕ × ℕ => z.1 < z.2.1 ∧ z.2.2 = 1) :=
      (nat_lt.comp fst (fst.comp snd)).and (Primrec.eq.comp (snd.comp snd) (const 1))
    have he : Primrec (fun z : (ℕ × ℕ) × ℕ => z.1.1) := fst.comp fst
    have hj : Primrec (fun z : (ℕ × ℕ) × ℕ => j z.1.2) := fst.comp (unpair.comp (snd.comp fst))
    have ht : Primrec (fun z : (ℕ × ℕ) × ℕ => t z.1.2 + z.2) :=
      nat_add.comp (snd.comp (unpair.comp (snd.comp fst))) snd
    exact ComputablePred.computable_of_manyOneReducible
      ⟨_,(hg.comp he.to_comp ht.to_comp).pair (hj.pair (d.emit_prim.comp (nat_sub.comp (prime_prim.comp he) (const 2)) hj)).to_comp,
        fun _ => Iff.rfl⟩ hh.computablePred
  · intro e
    obtain ⟨r,hr⟩ := hb e
    constructor
    · intro hn
      have hq : ¬(positive d (prime e)).Quiet := mt (hd e).mp hn
      unfold Machine.Quiet at hq
      push_neg at hq
      obtain ⟨i,hi,hne⟩ := hq (b e+1)
      have hone : (positive d (prime e)).emit i = 1 := by
        have := (positive d (prime e)).emit_le i
        omega
      refine ⟨Nat.pair i r,fun u => ?_⟩
      simp only [j,t,Nat.unpair_pair,hr _ (Nat.le_add_right r u)]
      exact ⟨hi,hone⟩
    · rintro ⟨m,hm⟩ hn
      obtain ⟨hlt,he⟩ := hm r
      rw [hr _ (Nat.le_add_left _ _)] at hlt
      exact h e _ hn hlt he

theorem Selects.last_exceeds (hd : Selects d NonTotal) (hb : LimitComputable b) :
    ∃ e j, NonTotal e ∧ b e < j ∧ Box.Last (positive d (prime e)) j := by
  obtain ⟨e,i,hn,hi,he⟩ := hd.exceeds hb
  obtain ⟨k,hk⟩ := (hd e).mpr hn
  let P := fun j => (positive d (prime e)).emit j = 1
  have hik : i ≤ k := by
    by_contra! h
    rw [hk i h.le] at he
    contradiction
  refine ⟨e,Nat.findGreatest P k,hn,hi.trans_le (Nat.le_findGreatest (P := P) hik he),
    Nat.findGreatest_spec (P := P) hik he,?_⟩
  intro t ht
  by_cases htk : k ≤ t
  · exact hk t htk
  · by_contra h
    have hp : P t := by
      have := (positive d (prime e)).emit_le t
      unfold P
      omega
    exact ht.not_ge (Nat.le_findGreatest (P := P) (lt_of_not_ge htk).le hp)

variable {n j : ℕ} (K : Type*) [Field K] [CharP K (prime n)]

theorem minimal_size [Infinite K] (d : Box Unit) (k : ℕ) :
    Realizes K (matrix (program d)) (1-(positive d (prime n)).reward k) (4^k) := by
  obtain ⟨t⟩ := tag_exists K k
  obtain ⟨s,hg,hs⟩ := exact_reward t (project d (prime_prime n))
  change Realizes K _ _ (RankClock.total k)
  refine ⟨NCPoly.matrices (Polynomial.encode s),?_⟩
  rw [Polynomial.encoded_rank _ s hg,←hs,System.score,Module.finrank_pi,Fintype.card_fin]

set_option synthInstance.maxSize 2000 in
set_option maxHeartbeats 1500000 in
theorem size_witness {s : Graphs.GraphInput} (h : Box.Last (positive d (prime n)) j)
    (he : ∀ k, rankSet K (graph (program d)) k = rankSet K (Graphs.graph s) k) :
    Graphs.SizeWitness K s (4^(j+1)) := by
  let p := program d
  let e := prime n-2
  let x := 1-(positive d (prime n)).value
  have hl : IsLeast (NCPoly.costs K (matrix p)) x := by
    unfold x
    rw [h.value]
    exact Polynomial.attained_if_stops _ (project _ (prime_prime n)) _ _ h.2
  have hr : ratios K (graph p) = ratios K (Graphs.graph s) := by
    ext y
    simp only [ratios,Set.mem_setOf_eq,←he,p]
  have hv : fractionalHaemers K (Graphs.graph s) = (offset p:ℝ)+x := by
    rw [fractionalHaemers,←hr]
    exact NCPoly.Graph.value _ _ hl.isGLB
  have attain {m : ℕ} (hm : 0 < m) (hu : Realizes K (matrix p) x m) :
      Graphs.AtSize K s m := by
    obtain ⟨X,hX⟩ := hu
    obtain ⟨c,hc,hg⟩ := NCPoly.Graph.exact (matrix p) K m
    have hx : (c:ℝ)/m = x := by
      apply le_antisymm
      · rw [hX]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hc.2 ⟨X,rfl⟩)) (by positivity)
      · obtain ⟨Y,hY⟩ := hc.1
        exact hl.2 ⟨m,hm,Y,by rw [hY]⟩
    refine ⟨hm,_,(he m) ▸ hg.1,?_⟩
    rw [hv,NCPoly.Graph.translate_div _ _ _ hm,hx]
    rfl
  constructor
  · obtain ⟨k,hk,X,hX⟩ := hl.1
    exact ⟨k,attain hk ⟨X,hX⟩⟩
  · have ht : d.numerator e (j+1) ≤ (offset p+1)*4^(j+1) := by
      rw [add_mul,one_mul]
      have := d.numerator_bound e (j+1)
      omega
    refine ⟨(offset p+1)*4^(j+1)-d.numerator e (j+1),?_⟩
    rw [hv]
    change _ + (1-(d.closed e).slow.value) = _
    rw [show (d.closed e).slow.value = (d.closed e).slow.reward (j+1) from h.value,
      d.reward_eq,Nat.cast_sub ht,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      Nat.cast_pow,Nat.cast_ofNat,sub_div,mul_div_cancel_right₀ _ (by positivity)]
    ring
  · intro r m hm hr'
    exact Box.Last.divisor (d := d) (e := e) h (offset p) hm (hr'.symm.trans hv)
  · intro hi
    apply attain (by positivity)
    unfold x
    rw [h.value]
    exact minimal_size (n := n) K d (j+1)

universe u

theorem denominator_growth :
    ∃ s : Graphs.GraphInput, ∀ b, LimitComputable b →
      ∃ e j, NonTotal e ∧ b (prime e) < j ∧
        ∀ (F : Type u) [Field F] [CharP F (prime e)], Graphs.SizeWitness F s (4^(j+1)) := by
  obtain ⟨c,hc⟩ := selects nonTotal_sigma
  obtain ⟨s,hs⟩ := Graphs.represents.{u} (graph (program (Search.search c)))
  refine ⟨s,fun b hb => ?_⟩
  obtain ⟨e,j,he,hj,h⟩ := hc.last_exceeds (hb.comp prime_prim.to_comp)
  exact ⟨e,j,he,hj,fun F _ _ => size_witness (n := e) F h (hs F)⟩

end
end RankUniversal.Calendar
