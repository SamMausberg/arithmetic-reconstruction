import Arithmetic.Rank.Fields.RankPrimeInverse

/-!
A candidate-counter test. When the characteristic selects a program
that never halts, the candidate counter stays zero forever. Otherwise
it eventually stays positive. No constant other than the characteristic
enters the schedule.
-/
namespace RankUniversal.Calendar
open Search Machine
open Nat.Partrec (Code)
noncomputable section

theorem reduce_halt {P : ℕ → Prop} (hp : REPred P) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e, P e ↔ Halt (f e) := by
  unfold REPred at hp
  have h := (hp.comp (Computable.fst.comp Computable.unpair)).map
    (Computable.const (0:ℕ)).to₂
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp h)
  refine ⟨fun e => Encodable.encode (c.curry e),?_,?_⟩
  · exact Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const c) Primrec.id)
  · intro e
    rw [Halt,Denumerable.ofNat_encode,Code.eval_curry,hc]
    simp [Nat.unpair_pair,Part.dom_iff_mem,Part.mem_assert_iff]

variable (b : Box Unit)

def watch : Schedule (Slowed (Cells b)) :=
  {program b with first := old (some b.done), second := old (some b.done)}

def idle : Machine (Slowed (Cells b)) :=
  {initial b with first := old (some b.done), second := old (some b.done)}

theorem idle_run (j : ℕ) : (idle b).run j = (initial b).run j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Machine.run,Machine.run,ih]
    rfl

theorem idle_top : (idle b).value = 1/3 := by
  rw [top_iff]
  intro j
  have hi : (idle b).run j (old (some b.done)) = 0 := by
    rw [idle_run]
    have he := congrFun ((model b false).slow_old j) (some b.done)
    refine he.trans ?_
    cases Factorial.count j <;> rfl
  exact (Machine.emit_one _ _).mpr ⟨hi,hi⟩

theorem watch_idle : (watch b).Tracks 0 (idle b) id := by
  refine ⟨rfl,rfl,?_⟩
  intro j i
  rw [idle_run,idle_run]
  exact (project_zero b).step j i

theorem watch_prime (n : ℕ) :
    (watch b).Tracks (prime n) (b.monitor (prime n-2)) (embed b (prime n-2)) := by
  refine ⟨rfl,rfl,?_⟩
  intro j i
  rw [Box.monitor_run,Box.monitor_run]
  exact (project b (prime_prime n)).step j i

def Watches (P : ℕ → Prop) :=
  ∀ n, (b.monitor (prime n-2)).value = 1/3 ↔ ¬ P n

theorem watches {P : ℕ → Prop} (hp : REPred P) :
    ∃ d, Watches d P := by
  obtain ⟨f,hf,he⟩ := reduce_halt hp
  obtain ⟨c,hc⟩ := Box.realizes_primrec (reindex_prim hf trial_prim)
  refine ⟨search c,fun n => ?_⟩
  rw [Box.monitored_top,he]
  let e := prime n-2
  change (∀ i, track c e i = 0) ↔ ¬ Halt (f n)
  constructor
  · intro hz
    have h := (correct hc e).mp ((silent_iff_bounded c e).mpr ⟨0,fun i => (hz i).le⟩)
    exact (trial_hole _).mp ((reindex_hole f trial n).mp h)
  · intro hn i
    have h₀ (t : ℕ) : reindex f trial (ask e 0 t) = 0 := by
      rw [reindex_eq,show e+2 = prime n from Nat.sub_add_cancel (prime_prime n).two_le,
        index_prime,trial_zero]
      exact (nonhalt_iff _ _).mp hn t
    obtain ⟨l,hl,k,hk⟩ := boundary hc e i
    have hm := track_mono c e hl
    have ht : track c e l ≤ 0 := by
      unfold track
      rw [hk]
      exact pair_le _ _ h₀ _
    omega

end
end RankUniversal.Calendar
