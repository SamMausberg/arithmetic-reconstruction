import Arithmetic.Rank.Machines.RankCellsDelay
import Arithmetic.Rank.Machines.RankTapeSlope

/-!
A stuttering realization of any primitive-recursive mesh sequence. Each
term occurs at some prime, in order, without any skipped publication.
-/
namespace RankUniversal.Cells
open Tape Tape.Printer Delay Graphs Graphs.Strict Primrec Filter
open Calendar (prime prime_prim prime_prime prime_index)
noncomputable section

variable {a : ℕ → ℕ} {b : Box (Fin 2)}
    (hb : Calculates b (digit a))

def readTime (m : ℕ) := latest hb (Factorial.count (m-2))

theorem readTime_prim : Primrec (readTime hb) := by
    have h : Primrec (printed b) := nat_sub.comp
      (run_primitive (Printer.machine b) (c b Control.stage))
      (run_primitive (Printer.machine b) (c b Control.publish))
    exact (h.comp (Factorial.count_prim.comp (nat_sub.comp Primrec.id (const 2)))).of_eq
      (fun _ => printed_eq hb _)

theorem readTime_mono : Monotone (readTime hb) :=
  fun _ _ h => latest_mono hb (Factorial.count_mono (Nat.sub_le_sub_right h 2))

theorem readTime_bound (m : ℕ) : readTime hb m ≤ m-1 :=
  (latest_le _ _).trans ((count_le _).trans (by omega))

theorem readTime_tendsto : Tendsto (readTime hb) atTop atTop := by
  have hm : Tendsto (fun m : ℕ => m-2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop (n+2)] with m h
    omega
  exact (latest_tendsto hb).comp (count_tendsto.comp hm)

theorem readTime_onto (i : ℕ) : ∃ n, readTime hb (prime n) = i := by
  obtain ⟨p,hp,he⟩ := prime_hit (clock hb i)
  refine ⟨Calendar.index p,?_⟩
  rw [readTime,prime_index hp,he]
  have hi := between hb (clock hb i)
  exact le_antisymm ((ordered hb).le_iff_le.mp hi.1)
    (Nat.le_of_lt_succ ((ordered hb).lt_iff_lt.mp hi.2))

def timed (b : Box (Fin 2)) (d : ℕ) := delay (writer b d)

theorem printed_at {m : ℕ} (hm : 2 ≤ m) (d : ℕ) (hd : d ≤ 2) :
    ((timed b d).state (m-1)).current = Display (digit a) d (readTime hb m) := by
  rw [show m-1=m-2+1 by omega,timed,simulated]
  exact shows_latest hb _ d hd

theorem stops (d : ℕ) (hd : d ≤ 2) (m j : ℕ) (hj : m + readTime hb m ≤ j) :
    (timed b d).digitAt m j = 0 := by
  by_cases hm : m = 0
  · subst m
    exact Writer.before_digit _ _ _ (by simp [seen])
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ j by omega)
    rw [Writer.stream_digit _ (by omega)]
    by_cases he : 2 ≤ m
    · rw [printed_at hb he d hd]
      exact if_neg (display_empty _ _ _ _ (Nat.le_of_add_le_add_left hj))
    · have h : m-1=0 := by omega
      rw [h]
      exact if_neg id

def amount (d m : ℕ) := (timed b d).reward m (m + readTime hb m)

theorem amount_zero (d : ℕ) : amount hb d 0 = 0 := by
  have h : readTime hb 0 = 0 := Nat.eq_zero_of_le_zero (readTime_bound _ _)
  rw [amount,h,Nat.zero_add,Writer.reward_zero]

theorem amount_exact (ha : ∀ i, a i < 4^i) (m : ℕ) (hm : 2 ≤ m) :
    (4:ℝ)^m * (amount hb 0 m + amount hb 1 m + amount hb 2 m) =
      (a (readTime hb m):ℝ) / 4^(readTime hb m) := by
  have hp : 0 < m := by omega
  simp only [amount,Writer.stream_reward _ hp,printed_at hb hm 0 (by decide),
    printed_at hb hm 1 (by decide),printed_at hb hm 2 (by decide),
    ← add_div,← Nat.cast_add,display_number ha]
  field_simp

universe u
theorem capture (ha : Primrec a) (h : ∀ i, a i < 4^i) :
    ∃ g B f, Sample.{u} g B f a ∧ Function.Surjective (fun i => f (prime i)) := by
  obtain ⟨b,hb⟩ := digits ha
  obtain ⟨g₀,b₀,h₀⟩ := transfer.{u} (timed b 0)
  obtain ⟨g₁,b₁,h₁⟩ := transfer.{u} (timed b 1)
  obtain ⟨g₂,b₂,h₂⟩ := transfer.{u} (timed b 2)
  let g := join (join g₀ g₁) g₂
  let B := b₀+b₁+b₂
  have hs (K : Type u) [Field K] (m : ℕ) [CharP K m] :
      val K g = B - (amount hb 0 m + amount hb 1 m + amount hb 2 m) ∧ Attained K g := by
    obtain ⟨v₀,t₀⟩ := h₀ K m _ (stops hb 0 (by decide) m)
    obtain ⟨v₁,t₁⟩ := h₁ K m _ (stops hb 1 (by decide) m)
    obtain ⟨v₂,t₂⟩ := h₂ K m _ (stops hb 2 (by decide) m)
    unfold g B amount
    rw [sum_value,sum_value,sum_attained,sum_attained,v₀,v₁,v₂,Nat.cast_add,Nat.cast_add]
    exact ⟨by ring,⟨t₀,t₁⟩,t₂⟩
  refine ⟨g,B,readTime hb,⟨readTime_mono hb,readTime_prim hb,readTime_bound hb,
    readTime_tendsto hb,?_,?_,?_⟩,readTime_onto hb⟩
  · intro K _ _
    simpa only [amount_zero,add_zero,sub_zero] using (hs K 0).1
  · intro K _ m _ hm
    have hm' : Nat.Prime m := (CharP.char_is_prime_or_zero K m).resolve_right hm.ne'
    rw [(hs K m).1,sub_sub_cancel]
    exact amount_exact hb h m hm'.two_le
  · intro K _
    exact (hs K (ringChar K)).2

end
end RankUniversal.Cells
