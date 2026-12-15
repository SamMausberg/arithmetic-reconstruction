import Arithmetic.Rank.Machines.RankTapeWriter
import Arithmetic.Rank.Machines.RankUniversalSizes

/-!
Clock and reader labelings for exact finite prefixes of any program.
-/
namespace RankUniversal.Tape
open Finset
open RankClock (width total width_step width_vanish sum_width count earlier
  starting Match count_twice count_earlier count_sum_type labels match_exists
  starting_iff count_sum start_size)

variable {ι I : Type*}
noncomputable section
open scoped Classical
namespace Writer
variable (p : Writer ι) (m : ℕ)

def readWidth (k j : ℕ) :=
  ∑ t ∈ range k, if j ≤ t then p.digitAt m t * 4^(k-(t+1)) * 2^j else 0

theorem read_vanish {k j : ℕ} (h : k ≤ j) : p.readWidth m k j = 0 := by
  unfold readWidth
  refine sum_eq_zero ?_
  intro t ht
  have ht' := mem_range.mp ht
  rw [if_neg (by omega)]

theorem read_step (k j : ℕ) :
    2*p.readWidth m k j = p.digitAt m j * width k j + p.readWidth m k (j+1) := by
  have h₀ : p.digitAt m j * width k j =
      ∑ t ∈ range k, if j = t then 2*(p.digitAt m t * 4^(k-(t+1)) * 2^j) else 0 := by
    simp only [sum_ite_eq,mem_range]
    unfold width
    split <;> ring
  rw [h₀, readWidth,readWidth,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  rcases lt_trichotomy j t with h|h|h
  · rw [if_pos h.le,if_neg h.ne,if_pos (show j+1 ≤ t from h), pow_succ]
    ring
  · subst t
    simp
  · simp [not_le.mpr h,h.ne',show ¬j+1≤t by omega]

theorem read_le_width (k j : ℕ) : p.readWidth m k j ≤ width k j := by
  by_cases hj : j ≤ k
  · refine Nat.decreasingInduction (n := k)
      (motive := fun i _ => p.readWidth m k i ≤ width k i) ?_ ?_ hj
    · intro i _ hi
      have h₁ := p.read_step m k i
      have h₂ := width_step k i
      have h₃ := Nat.mul_le_mul_right (width k i) (p.digit_bound m i)
      omega
    · simp [p.read_vanish m le_rfl,width_vanish le_rfl]
  · rw [p.read_vanish m (by omega : k ≤ j)]
    exact Nat.zero_le _

theorem sum_read (k : ℕ) : ∑ j ∈ range k, p.readWidth m k j ≤ total k := by
  apply le_trans _ (sum_width k)
  exact sum_le_sum (fun i _ => p.read_le_width m k i)

theorem read_zero (k : ℕ) : (p.readWidth m k 0:ℝ) = total k * p.reward m k := by
  unfold readWidth total reward
  rw [Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat,mul_sum]
  apply sum_congr rfl
  intro t ht
  rw [if_pos (Nat.zero_le t),pow_zero,mul_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have h := mem_range.mp ht
  rw [← mul_div_assoc, eq_div_iff (by positivity),mul_assoc,← pow_add,
    Nat.sub_add_cancel h,mul_comm]

def emitting : Option ℕ → Option ℕ
  | some j => if p.digitAt m j = 1 then some j else none
  | none => none

theorem emitting_iff (v : Option ℕ) (j : ℕ) :
    p.emitting m v = some j ↔ v = some j ∧ p.digitAt m j = 1 := by
  cases v with
  | none => simp [emitting]
  | some k =>
    simp only [emitting]
    split <;> simp_all <;> aesop

theorem count_emitting [Fintype I] (a : I → Option ℕ) (j : ℕ) :
    count (p.emitting m ∘ a) j = p.digitAt m j * count a j := by
  by_cases h : p.digitAt m j = 1
  · simp [count_sum,emitting_iff,h]
  · have h₀ : p.digitAt m j = 0 := by have := p.digit_bound m j; omega
    simp [count_sum,emitting_iff,h₀]

end Writer

def Mask (p : Writer ι) (m : ℕ) {k : ℕ} (l : Layout p.base k I) :=
  ∀ z i, l.read.dst z = .inl i → p.emits m z.1

theorem layout_exists (p : Writer ι) (m : ℕ) (k : ℕ) :
    ∃ l : Layout p.base k (Fin (total k)), count l.b 0 = p.readWidth m k 0 ∧ Mask p m l := by
  obtain ⟨a,ha⟩ := labels k _ (width k) (sum_width k) (fun _ h => width_vanish h)
  obtain ⟨b,hb⟩ := labels k _ (p.readWidth m k) (p.sum_read m k) (fun _ h => p.read_vanish m h)
  have h₁ : Nonempty (Match (RankClock.twice (starting ∘ a))
      (fun _ : Fin (total k) => some 0)) := by
    apply match_exists
    intro j
    rw [count_twice]
    by_cases hj : j = 0
    · subst j
      have h' : count (starting ∘ a) 0 = count a 0 := by simp [count_sum,starting_iff]
      rw [h',ha]
      simpa [count_sum] using start_size k
    · simp [count_sum,starting_iff,hj]
  have h₂ : Nonempty (Match (RankClock.twice (earlier ∘ a)) a) := by
    apply match_exists
    intro j
    rw [count_twice,count_earlier,ha,ha]
    exact width_step k j
  have h₃ : Nonempty (Match (RankClock.twice b) (Sum.elim (p.emitting m ∘ a) (earlier ∘ b))) := by
    apply match_exists
    intro j
    rw [count_twice,count_sum_type,p.count_emitting,count_earlier,ha,hb,hb]
    exact (p.read_step m k j).le
  let h := Classical.choice h₃
  let r : Match (RankClock.twice b) (Sum.elim (p.base.emitting ∘ a) (earlier ∘ b)) :=
    ⟨h.dst,by
      intro z
      have hz := h.label z
      cases he : h.dst z with
      | inl i =>
        rw [he] at hz
        exact (p.base.emitting_iff (a i) z.1).mpr
          ⟨((p.emitting_iff m (a i) z.1).mp hz).1,p.ready _⟩
      | inr i => rwa [he] at hz⟩
  refine ⟨⟨a,b,?_,?_,Classical.choice h₁,Classical.choice h₂,r⟩,hb 0,?_⟩
  · intro i j hij
    have h := count_pos hij
    by_contra! hj
    rw [ha,width_vanish hj] at h
    omega
  · intro i j hij
    have h := count_pos hij
    by_contra! hj
    rw [hb,p.read_vanish m hj] at h
    omega

  · intro z i he
    change h.dst z = Sum.inl i at he
    have hz := h.label z
    rw [he] at hz
    have hd := ((p.emitting_iff m (a i) z.1).mp hz).2
    by_contra hc
    simp [Writer.digitAt,hc] at hd

end
end RankUniversal.Tape
