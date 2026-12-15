import Arithmetic.Rank.Machines.RankCellsHierarchy
import Arithmetic.Rank.Machines.RankCellsStream

/-!
Use the universal oracle only for defining the limiting stream.
On each individual finite prefix the bounded oracle eventually agrees.
A failure increments the candidate. This happens finitely often iff
some row of the partially computable function is total.
-/
namespace RankUniversal.Cells
open Filter Search Primrec
noncomputable section

def pulse (g : Predicate) (e i : ℕ) :=
  let z := Search.pair g e i
  if g (ask e z.1 z.2) = 0 then 0 else 1

theorem pulse_le (g : Predicate) (e i : ℕ) : pulse g e i ≤ 1 := by
  dsimp only [pulse]; split <;> omega

theorem candidate (g : Predicate) (e i : ℕ) :
    (Search.pair g e (i+1)).1 = (Search.pair g e i).1 + pulse g e i := by
  rw [Search.pair,Search.advance,pulse]
  split <;> simp

theorem candidate_mono (g : Predicate) (e : ℕ) :
    Monotone (fun i => (Search.pair g e i).1) :=
  monotone_nat_of_le_succ (fun i => by rw [candidate]; exact Nat.le_add_right _ _)

theorem stopped (g : Predicate) (e : ℕ) :
    (∃ k, ∀ i ≥ k, pulse g e i = 0) ↔ Hole g e := by
  rw [← bounded_iff]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨(Search.pair g e k).1,?_⟩
    intro t
    rcases Nat.le_total t k with h|h
    · exact candidate_mono g e h
    · induction t,h using Nat.le_induction with
      | base => exact le_rfl
      | succ t ht ih => rw [candidate,hk t ht,add_zero]; exact ih
  · intro h
    obtain ⟨k,hk⟩ := bounded_stable (candidate_mono g e) h
    refine ⟨k,?_⟩
    intro t ht
    have he := candidate g e t
    rw [hk (t+1) (by omega),hk t ht] at he
    omega

def stream (g : Predicate) (e : ℕ) : Stream where
  emit j := RankClock.emit j * pulse g e (Factorial.count j)
  emit_le j := by simpa using Nat.mul_le_mul (RankClock.emit_le j) (pulse_le g e (Factorial.count j))

theorem sparse (g : Predicate) (e : ℕ) : (stream g e).Sparse := by
  intro n
  refine ⟨(n+1).factorial+1,Nat.succ_pos _,?_⟩
  intro j hj hj'
  have he : RankClock.emit j = 0 := by
    apply Factorial.before_next (n+1) j (Nat.succ_pos _) (by omega)
    unfold RankClock.atTime
    rw [Nat.factorial_succ (n+1)]
    have hh := Nat.self_le_factorial (n+1)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm _ n] at hj'
    rw [Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.one_mul]
    omega
  simp [stream,he]

theorem quiet (g : Predicate) (e : ℕ) : (stream g e).Quiet ↔ Hole g e := by
  rw [← stopped]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    intro i hi
    have he : k ≤ RankClock.atTime (i+1) := by
      unfold RankClock.atTime
      have := Nat.self_le_factorial (i+1)
      omega
    have hh := hk _ he
    simpa [stream,Factorial.at_event _ (Nat.succ_pos i),
      Factorial.count_event _ (Nat.succ_pos i)] using hh
  · rintro ⟨k,hk⟩
    refine ⟨(k+1).factorial,?_⟩
    intro i hi
    have he : k ≤ Factorial.count i :=
      ((Nat.le_succ _).trans_eq (Factorial.count_after k).symm).trans (Factorial.count_mono hi)
    simp [stream,hk _ he]

theorem pair_agree (e i : ℕ) :
    ∀ᶠ t in atTop, Search.pair (trial t) e i = Search.pair oracle e i := by
  induction i with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ i ih =>
    filter_upwards [ih,trial_limit (ask e (Search.pair oracle e i).1
      (Search.pair oracle e i).2)] with t h₁ h₂
    rw [Search.pair,Search.pair,h₁,Search.advance,Search.advance,h₂]

theorem pulse_agree (e i : ℕ) : ∀ᶠ t in atTop, pulse (trial t) e i = pulse oracle e i := by
  filter_upwards [pair_agree e i,trial_limit (ask e (Search.pair oracle e i).1
    (Search.pair oracle e i).2)] with t h₁ h₂
  simp only [pulse,h₁,h₂]

theorem reward_agree (e k : ℕ) :
    ∀ᶠ t in atTop, (stream (trial t) e).reward k = (stream oracle e).reward k := by
  induction k with
  | zero => exact Eventually.of_forall (fun t => by simp [Stream.reward_zero])
  | succ k ih =>
    filter_upwards [ih,pulse_agree e (Factorial.count k)] with t h₁ h₂
    rw [Stream.reward_step,Stream.reward_step,h₁]
    simp only [stream,h₂]

def limit (e : ℕ) := (stream oracle e).value

theorem rational (e : ℕ) : Postfix.RationalValue (limit e) ↔ totalRow e := by
  rw [← oracle_row,← quiet]
  exact ⟨fun h => Classical.byContradiction fun he =>
    ((stream oracle e).value_liouville (sparse _ _) he).transcendental h.algebraic,
    Stream.value_rational _⟩

theorem algebraic (e : ℕ) : IsAlgebraic ℤ (limit e) ↔ totalRow e := by
  refine ⟨?_,fun h => ((rational e).mpr h).algebraic⟩
  rw [← oracle_row,← quiet]
  exact fun h => Classical.byContradiction fun he =>
    ((stream oracle e).value_liouville (sparse _ _) he).transcendental h

theorem liouville (e : ℕ) : Liouville (limit e) ↔ ¬totalRow e := by
  refine ⟨fun h ht => h.transcendental ((algebraic e).mpr ht),?_⟩
  rw [← oracle_row,← quiet]
  exact Stream.value_liouville _ (sparse _ _)

end
end RankUniversal.Cells
