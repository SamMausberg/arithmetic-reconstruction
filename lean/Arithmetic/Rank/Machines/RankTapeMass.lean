import Arithmetic.Rank.Machines.RankTapeSlope
import Arithmetic.Rank.Decidability.RankStrictChoice

/-!
Finite approximations to a halting real. Each bounded computation can
contribute a single quaternary digit. A later positive answer changes
the limiting value by at least the full weight of its digit.
-/
namespace RankUniversal.Tape.Halting
open Filter Primrec
open Nat.Partrec (Code)
open Nat.Partrec.Code (evaln)
open scoped Topology
noncomputable section

def digit (t e : ℕ) := if evaln t (Denumerable.ofNat Code e) 0 = none then 0 else 1

theorem digit_prim : Primrec₂ digit := Primrec₂.mk <|
  Primrec.ite (Primrec.eq.comp (Code.primrec_evaln.comp
    ((fst.pair ((Primrec.ofNat Code).comp snd)).pair (const 0))) (const none))
    (const 0) (const 1)

theorem digit_le (t e : ℕ) : digit t e ≤ 1 := by unfold digit; split <;> omega

theorem digit_mono {t u : ℕ} (htu : t ≤ u) (e : ℕ) : digit t e ≤ digit u e := by
  unfold digit
  cases h : evaln t (Denumerable.ofNat Code e) 0 with
  | none => simp
  | some a =>
    have he : evaln u (Denumerable.ofNat Code e) 0 = some a := Code.evaln_mono htu h
    simp [he]

theorem digit_zero (e : ℕ) : ¬ Halt e ↔ ∀ t, digit t e = 0 := by
  rw [Halt,nonhalt_iff]
  apply forall_congr'
  intro t
  unfold digit
  split <;> simp_all

def num (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => 4*num t j + digit t j

theorem num_prim : Primrec₂ num := by
  have h : Primrec₂ (fun t (p : ℕ × ℕ) => 4*p.2 + digit t p.1) :=
    Primrec₂.mk (nat_add.comp (nat_mul.comp (const 4) (snd.comp snd))
      (digit_prim.comp fst (fst.comp snd)))
  apply (nat_rec (const 0) h).of_eq
  intro t j
  induction j with
  | zero => rfl
  | succ j ih => dsimp only; rw [ih]; rfl

theorem num_bound (t j : ℕ) : 3*num t j + 1 ≤ 4^j := by
  induction j with
  | zero => simp [num]
  | succ j ih => rw [num,pow_succ]; have := digit_le t j; omega

def sum (t j : ℕ) : ℝ := (num t j:ℝ)/4^j

theorem sum_step (t j : ℕ) : sum t (j+1) = sum t j + (digit t j:ℝ)/4^(j+1) := by
  rw [sum,sum,num,pow_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

theorem sum_mono (t : ℕ) : Monotone (sum t) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [sum_step]
  exact le_add_of_nonneg_right (by positivity)

theorem growing {t u : ℕ} (htu : t ≤ u) (j : ℕ) : sum t j ≤ sum u j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [sum_step,sum_step]
    exact add_le_add ih (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (digit_mono htu j)) (by positivity))

theorem jump {t u e : ℕ} (htu : t ≤ u) (ht : digit t e = 0) (hu : digit u e = 1)
    (j : ℕ) (hj : e+1 ≤ j) :
    sum t j + 1/4^(e+1) ≤ sum u j := by
  induction j,hj using Nat.le_induction with
  | base =>
    rw [sum_step,sum_step,ht,hu,Nat.cast_zero,Nat.cast_one,zero_div,add_zero]
    exact add_le_add_right (growing htu _) _
  | succ j _ ih =>
    rw [sum_step,add_right_comm,sum_step]
    exact add_le_add ih (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (digit_mono htu j)) (by positivity))

def mass (t : ℕ) := sum t t

theorem mass_mono : Monotone mass :=
  fun t u h => (sum_mono t h).trans (growing h u)

theorem mass_bound (t : ℕ) : mass t ≤ 1/3 := by
  change (num t t:ℝ)/4^t ≤ 1/3
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
  exact_mod_cast (show 3*num t t ≤ 4^t by have := num_bound t t; omega)

theorem mass_bdd : BddAbove (Set.range mass) := by
  refine ⟨1/3,?_⟩
  rintro _ ⟨i,rfl⟩
  exact mass_bound i

def x : ℝ := 1/2 - ⨆ t, mass t

def upper (t : ℕ) : ℝ := 1/2 - mass t

theorem lower_bound : 1/6 ≤ x := by
  have hh : (⨆ t, mass t) ≤ 1/3 := ciSup_le mass_bound
  unfold x
  linarith only [hh]

theorem upper_bound (t : ℕ) : x ≤ upper t := sub_le_sub_left (le_ciSup mass_bdd t) _

theorem antitone : Antitone upper := fun _ _ h => sub_le_sub_left (mass_mono h) _

theorem convergence : Tendsto upper atTop (𝓝 x) :=
  tendsto_const_nhds.sub (tendsto_atTop_ciSup mass_mono mass_bdd)

theorem future {e : ℕ} (h : Halt e) {t : ℕ} (ht : digit t e = 0) :
    1/4^(e+1) ≤ upper t - x := by
  have he := mt (digit_zero e).mpr (not_not.mpr h)
  push_neg at he
  obtain ⟨u,hu⟩ := he
  let w := max t (max u (e+1))
  have ht' : t ≤ w := le_max_left _ _
  have hu' : u ≤ w := (le_max_left _ _).trans (le_max_right _ _)
  have hw : e+1 ≤ w := (le_max_right _ _).trans (le_max_right _ _)
  have hd : digit w e = 1 := by
    have := digit_le w e
    have := digit_mono hu' e
    omega
  have h₁ := jump ht' ht hd w hw
  have h₂ : mass t ≤ sum t w := sum_mono t ht'
  have h₃ : sum w w ≤ ⨆ j, mass j := le_ciSup mass_bdd w
  unfold upper x
  linarith only [h₁,h₂,h₃]

def magnitude (t : ℕ) := 2*4^t - 4*num t t

theorem mag_prim : Primrec magnitude :=
  nat_sub.comp (nat_mul.comp (const 2) Box.power_four)
    (nat_mul.comp (const 4) (num_prim.comp Primrec.id Primrec.id))

theorem upper_ratio (t : ℕ) : upper t = (magnitude t:ℝ)/(4*4^t) := by
  have h : 4*num t t ≤ 2*4^t := by have := num_bound t t; omega
  rw [upper,mass,sum,magnitude,Nat.cast_sub h]
  push_cast
  field_simp
  ring

end
end RankUniversal.Tape.Halting
