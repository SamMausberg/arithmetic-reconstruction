import Arithmetic.Rank.Profiles.GraphProfiles
import Mathlib.Data.Nat.GCD.Basic

/-!
# Attainment spectra

Zero is adjoined to the set of exact sizes. At a rational value the reduced
denominator divides every such size, and division leaves an additive submonoid.
-/
namespace RankGap.Profiles
open Graph922
noncomputable section
variable {α K : Type*} [Fintype α] [Field K] {G : SimpleGraph α} {t m N r : ℕ}

def optimal (K : Type*) [Field K] (G : SimpleGraph α) (n : ℕ) : Prop :=
  ∃ r ∈ rankSet K G n, (r:ℝ) = fractionalHaemers K G * n

theorem optimal_zero (K : Type*) [Field K] (G : SimpleGraph α) : optimal K G 0 := by
  have h := (minimum K G 0).1
  rw [(subadd K G).1] at h
  exact ⟨0,h,by simp⟩

theorem at_least (hr : r ∈ rankSet K G N) :
    fractionalHaemers K G * N ≤ (r:ℝ) := by
  by_cases hn : N = 0
  · simp [hn]
  have hp := Nat.pos_of_ne_zero hn
  exact (le_div_iff₀ (Nat.cast_pos.mpr hp)).mp (value_le hp hr)

theorem optimal_add {a b : ℕ} (ha : optimal K G a) (hb : optimal K G b) :
    optimal K G (a+b) := by
  obtain ⟨r,hr,h₁⟩ := ha
  obtain ⟨s,hs,h₂⟩ := hb
  obtain ⟨q,hq,h₃⟩ := rank_add_le hr hs
  refine ⟨q,hq,le_antisymm ?_ (at_least hq)⟩
  rw [Nat.cast_add,mul_add,←h₁,←h₂]
  exact_mod_cast h₃

theorem optimal_iff_mem :
    (∃ n, 0 < n ∧ optimal K G n) ↔ fractionalHaemers K G ∈ ratios K G := by
  constructor
  · rintro ⟨n,hn,r,hr,he⟩
    exact ⟨n,hn,r,hr,(eq_div_iff (Nat.cast_pos.mpr hn).ne').mpr he.symm⟩
  rintro ⟨n,hn,r,hr,he⟩
  exact ⟨n,hn,r,hr,((eq_div_iff (Nat.cast_pos.mpr hn).ne').mp he).symm⟩

theorem rational_eq (hm : 0 < m) (hv : fractionalHaemers K G = (t:ℝ)/m) :
    optimal K G N ↔ ∃ r ∈ rankSet K G N, t*N = m*r := by
  have he (r : ℕ) : (r:ℝ) = fractionalHaemers K G * N ↔ t*N=m*r := by
    rw [hv,div_mul_eq_mul_div,eq_div_iff (Nat.cast_pos.mpr hm).ne',eq_comm,mul_comm (r:ℝ)]
    exact_mod_cast Iff.rfl
  exact exists_congr fun r => and_congr_right fun _ => he r

theorem reduced (hm : 0 < m) (hcop : Nat.Coprime t m)
    (hv : fractionalHaemers K G = (t:ℝ)/m) :
    ∃ S : Set ℕ, 0 ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a+b ∈ S) ∧
      ∀ n, optimal K G n ↔ ∃ d ∈ S, n=m*d := by
  refine ⟨{d | optimal K G (m*d)},by simpa using optimal_zero K G,?_,?_⟩
  · intro a ha b hb
    change optimal K G (m*(a+b))
    rw [mul_add]
    exact optimal_add ha hb
  intro n
  constructor
  · intro h
    obtain ⟨r,_,he⟩ := (rational_eq hm hv).mp h
    have hd : m ∣ n := hcop.symm.dvd_of_dvd_mul_left ⟨r,he⟩
    obtain ⟨d,rfl⟩ := hd
    exact ⟨d,h,rfl⟩
  rintro ⟨d,hd,rfl⟩
  exact hd

theorem rate (hm : 0 < m)
    (hl : ∀ n : ℕ, 0 < n → ∀ r ∈ rankSet K G n, t*n ≤ m*r)
    (hu : ∀ d : ℕ, 0 < d → ∃ r ∈ rankSet K G (m*d), r ≤ t*d+1) :
    fractionalHaemers K G = (t:ℝ)/m := by
  apply le_antisymm
  · by_contra! h
    have h' := (div_lt_iff₀ (Nat.cast_pos.mpr hm)).mp h
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h')
    obtain ⟨r,hr,hle⟩ := hu (n+1) (Nat.succ_pos _)
    have hb := at_least hr
    rw [Nat.cast_mul,Nat.cast_succ,←mul_assoc] at hb
    have h₁ : (r:ℝ) ≤ t*((n:ℝ)+1)+1 := by exact_mod_cast hle
    have hx := (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp hn
    rw [sub_mul] at hx
    exact (not_lt_of_ge (hb.trans h₁)) ((add_comm _ _).trans_lt (lt_sub_iff_add_lt.mp hx))
  apply le_csInf (ratios_nonempty K G)
  rintro _ ⟨n,hn,r,hr,rfl⟩
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn),mul_comm (r:ℝ)]
  exact_mod_cast hl n hn r hr

end
end RankGap.Profiles
