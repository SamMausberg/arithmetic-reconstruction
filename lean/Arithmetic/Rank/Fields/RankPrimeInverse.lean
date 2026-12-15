import Arithmetic.Rank.Fields.RankPrimeProfile
import Arithmetic.Rank.Decidability.RankStrictMonitor

/-!
A one-step delayed complement. The extra register starts at zero
and then emits exactly when its reference did not. The two limiting
values obey a fixed affine identity, including in characteristic zero.
-/
namespace RankUniversal.Calendar
open Rule
noncomputable section
variable {ι κ : Type*}

def flipTable (u : ι → Rule ι) (a b : ι) : Option ι → Rule (Option ι)
  | none => branch (some a) (branch (some b) one zero) zero
  | some i => rename some time (u i)

def flip (p : Schedule ι) : Schedule (Option ι) :=
  ⟨flipTable p.hit p.first p.second,flipTable p.miss p.first p.second,none,none⟩

def inverse (q : Machine ι) : Machine (Option ι) :=
  ⟨flipTable q.update q.first q.second,none,none⟩

theorem inverse_run (q : Machine ι) (j : ℕ) :
    (inverse q).run j ∘ some = q.run j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext i
    change val j ((inverse q).run j) (flipTable q.update q.first q.second (some i)) = _
    rw [flipTable,rename_val,ih]
    rfl

theorem inverse_bit (q : Machine ι) (j : ℕ) :
    (inverse q).run (j+1) none = q.emit j := by
  change val j ((inverse q).run j) (flipTable q.update q.first q.second none) = _
  have hi (i : ι) : (inverse q).run j (some i) = q.run j i := congrFun (inverse_run q j) i
  simp only [flipTable,val,hi,Machine.emit]
  split_ifs <;> simp_all

theorem inverse_step (q : Machine ι) (j : ℕ) :
    (inverse q).emit (j+1) + q.emit j = 1 := by
  have he := q.emit_le j
  change (if (inverse q).run (j+1) none = 0 ∧ (inverse q).run (j+1) none = 0
      then 1 else 0) + q.emit j = 1
  rw [inverse_bit]
  split <;> omega

theorem flip_tracks {p : Schedule ι} {q : Machine κ} {m : ℕ} {f : ι → κ}
    (r : p.Tracks m q f) : (flip p).Tracks m (inverse q) (Option.map f) := by
  refine ⟨rfl,rfl,?_⟩
  intro j i
  have hi (i : ι) : (inverse q).run j (some (f i)) = q.run j (f i) :=
    congrFun (inverse_run q j) (f i)
  cases i with
  | none =>
    rw [Option.map_none,inverse_bit]
    simp only [Schedule.next,flip,flipTable,ite_self,val,Function.comp_apply,
      Option.map_some]
    rw [hi,hi,r.first,r.second,Machine.emit]
    split_ifs <;> simp_all
  | some i =>
    have hr : (inverse q).run j ∘ some ∘ f = q.run j ∘ f :=
      funext hi
    rw [Option.map_some,show (inverse q).run (j+1) (some (f i)) = q.run (j+1) (f i)
      from congrFun (inverse_run q (j+1)) _,r.step]
    by_cases h : m ∣ j+1 <;> simp [Schedule.next,flip,h,flipTable,rename_val,val,
      Function.comp_assoc,hr]

theorem flip_reward (q : Machine ι) (k : ℕ) :
    4*(inverse q).reward (k+1) + q.reward k + Machine.tail k = 4/3 := by
  induction k with
  | zero =>
    rw [Machine.reward_step,Machine.reward_zero,Machine.reward_zero,
      show (inverse q).emit 0 = 1 from rfl]
    norm_num [Machine.tail]
  | succ k ih =>
    rw [Machine.reward_step,Machine.reward_step q, pow_succ (4:ℝ) (k+1)]
    rw [Machine.tail_step k] at ih
    have he : ((inverse q).emit (k+1):ℝ) + q.emit k = 1 := by
      exact_mod_cast inverse_step q k
    have he' := congrArg (fun x : ℝ => x/4^(k+1)) he
    dsimp only at he'
    rw [add_div] at he'
    rw [←div_div]
    linarith only [he',ih]

theorem flip_value (q : Machine ι) : 4*(inverse q).value + q.value = 4/3 := by
  have hx (k : ℕ) : |4*(inverse q).value + q.value - 4/3| ≤ Machine.tail k := by
    obtain ⟨h₁,h₂⟩ := q.error_bound k
    obtain ⟨h₃,h₄⟩ := (inverse q).error_bound (k+1)
    have ht : 4*Machine.tail (k+1) = Machine.tail k := by
      unfold Machine.tail
      rw [pow_succ]
      ring
    change _ ≤ _ + Machine.tail k at h₂
    change _ ≤ _ + Machine.tail (k+1) at h₄
    apply abs_le.mpr
    constructor <;> linarith only [h₁,h₂,h₃,h₄,ht,flip_reward q k]
  by_contra hn
  obtain ⟨n,h⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr hn))
  have hs : Machine.tail n ≤ 1/((n:ℝ)+1) := by
    apply one_div_le_one_div_of_le (by positivity)
    have hm : n+1 ≤ 4^n := Nat.lt_pow_self (by decide)
    exact_mod_cast (show n+1 ≤ 3*4^n by omega)
  exact h.not_ge ((hx n).trans hs)

end
end RankUniversal.Calendar
