import Arithmetic.Rank.Fields.RankPrimeLower
import Arithmetic.Rank.Machines.RankUniversalExact
import Arithmetic.Rank.Decidability.RankSigmaDelay

/-!
Exact finite witnesses for the date operator and the rule-table switch.
They use the same coordinate labelings as the reference program.
-/
namespace RankUniversal.Calendar
open LinearMap Module
open RankClock (diag mask starting splitPair)
open Tag (scale bit)
noncomputable section

variable {ι κ I K : Type*} [Field K] {m k : ℕ} {p : Schedule ι} {q : Machine κ} {f : ι → κ}

def date (K : Type*) [Field K] : Option ℕ → K
  | none => 1
  | some j => ((j+1:ℕ):K)

def event (K : Type*) [Field K] (m : ℕ) : Option ℕ → K
  | none => 0
  | some j => if m ∣ j+1 then 1 else 0

variable (l : Layout q k I) (t : Tag K k) (r : p.Tracks m q f)

theorem init_date (x : I → K) :
    diag (date K ∘ l.a) (diag (mask (starting ∘ l.a)) x) =
      diag (mask (starting ∘ l.a)) x := by
  funext i
  rcases he : l.a i with _|(_|n) <;> simp [date,mask,starting,he]

theorem step_date (x : I → K) :
    twice (diag (date K ∘ l.a)) (splitPair (l.clock.pull x)) =
      splitPair (l.clock.pull (diag (date K ∘ l.a) x + x)) := by
  let g (a : Option ℕ) := date K a+1
  have he : diag (g ∘ l.a) x = diag (date K ∘ l.a) x+x := by
    funext i
    simp [g,add_mul]
  rw [← he]
  exact l.pull_clock (date K) g (fun j _ => by simp [date,g]) x

theorem hit_date [CharP K m] (x : I → K) :
    diag (event K m ∘ l.a) (diag (date K ∘ l.a) x) = 0 := by
  funext i
  cases he : l.a i with
  | none => simp [event,he]
  | some j =>
    by_cases h : m ∣ j+1
    · simp [event,date,he,h,(CharP.cast_eq_zero_iff K m (j+1)).mpr h]
    · simp [event,he,h]

theorem miss_date [CharP K m] (x : I → K) :
    diag (fun i => (date K (l.a i))⁻¹) (diag (date K ∘ l.a) x) =
      x-diag (event K m ∘ l.a) x := by
  funext i
  cases he : l.a i with
  | none => simp [event,date,he]
  | some j =>
    by_cases h : m ∣ j+1
    · simp [event,date,he,h,(CharP.cast_eq_zero_iff K m (j+1)).mpr h]
    · have hp := mt (CharP.cast_eq_zero_iff K m (j+1)).mp h
      simp only [event,date,he,RankClock.diag_apply,Function.comp_apply,if_neg h,Pi.sub_apply,
        inv_mul_cancel_left₀ hp,zero_mul,sub_zero]

theorem op_composed {R : Type*} [OfNat R 1] [Add R] [Sub R] [Mul R]
    (Z Z' H : R) (X B : κ → R) (f : ι → κ) (a : Rule ι) :
    Rule.op Z Z' H (X ∘ f) (B ∘ f) a = Rule.op Z Z' H X B (Rule.rename f .time a) := by
  induction a <;> simp [Rule.op,Rule.rename, *]

def choose (m : ℕ) (a b : Option ℕ → K) (v : Option ℕ) :=
  a v * event K m v + b v * (1-event K m v)

def result (t : Tag K k) (m : ℕ) (q : Machine κ) (f : ι → κ) (p : Schedule ι) (i : ι) :=
  choose m (t.update q (Rule.rename f .time (p.hit i))) (t.update q (Rule.rename f .time (p.miss i)))

theorem op_date (i : ι) (x : I → K) :
    p.op (scale t.z) (scale t.z⁻¹) (diag (t.time ∘ l.a))
      (diag (event K m ∘ l.a)) (fun i => diag (t.reg q (f i) ∘ l.a))
      (fun i => diag (bit q (f i) ∘ l.a)) i x =
      diag (result t m q f p i ∘ l.a) x := by
  have h (a : Rule ι) (y : I → K) :
      Rule.op (scale t.z) (scale t.z⁻¹) (diag (t.time ∘ l.a))
        (fun i => diag (t.reg q (f i) ∘ l.a)) (fun i => diag (bit q (f i) ∘ l.a)) a y =
      diag (t.update q (Rule.rename f .time a) ∘ l.a) y := by
    rw [← t.op_diag]
    exact congrArg (fun B : End K (I → K) => B y) (op_composed (scale t.z) (scale t.z⁻¹) (diag (t.time ∘ l.a)) (fun i => diag (t.reg q i ∘ l.a)) (fun i => diag (bit q i ∘ l.a)) f a)
  rw [Schedule.op,add_apply,End.mul_apply,End.mul_apply,h,h]
  funext u
  simp [result,choose]
  ring

include r in
theorem result_step (j : ℕ) (i : ι) :
    t.reg q (f i) (some (j+1)) = result t m q f p i (some j) := by
  simp only [Tag.reg,result,choose,event,t.update_value,Rule.rename_val,Rule.val,r.step,
    Schedule.next]
  split <;> simp

include r in
theorem advance_date (i : ι) (x : I → K) :
    twice (diag (t.reg q (f i) ∘ l.a)) (splitPair (l.clock.pull x)) =
      splitPair (l.clock.pull (p.op (scale t.z) (scale t.z⁻¹) (diag (t.time ∘ l.a))
        (diag (event K m ∘ l.a)) (fun i => diag (t.reg q (f i) ∘ l.a))
        (fun i => diag (bit q (f i) ∘ l.a)) i x)) := by
  rw [op_date]
  exact l.pull_clock _ _ (fun j _ => result_step t r j i) x

end
end RankUniversal.Calendar
