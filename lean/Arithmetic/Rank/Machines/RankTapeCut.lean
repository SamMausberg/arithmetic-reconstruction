import Arithmetic.Rank.Machines.RankTapeMass

/-!
Cut conventions use nonnegative rational codes. All real numbers at
issue are positive, so these are enough to distinguish computability
from one-sided semicomputability.
-/
namespace RankUniversal.Tape
open Filter Primrec
open scoped Topology
noncomputable section

def LowerCE (z : ℝ) := REPred (fun u => rat u < z)
def UpperCE (z : ℝ) := REPred (fun u => z < rat u)

def top (u : ℕ) := (Nat.unpair u).1
def bot (u : ℕ) := (Nat.unpair u).2+1

theorem rat_eq (u : ℕ) : rat u = (top u:ℝ)/bot u := by simp [rat,top,bot]
theorem bot_pos (u : ℕ) : 0 < bot u := Nat.succ_pos _
theorem top_prim : Primrec top := fst.comp unpair
theorem bot_prim : Primrec bot := succ.comp (snd.comp unpair)

theorem rat_lt : PrimrecRel (fun u v => rat u < rat v) := by
  apply (nat_lt.comp (nat_mul.comp (top_prim.comp fst) (bot_prim.comp snd))
    (nat_mul.comp (top_prim.comp snd) (bot_prim.comp fst))).of_eq
  rintro ⟨u,v⟩
  simp only [rat_eq,div_lt_div_iff₀ ((Nat.cast_pos (α:=ℝ)).mpr (bot_pos u))
    ((Nat.cast_pos (α:=ℝ)).mpr (bot_pos v))]
  norm_cast

def boost (t u : ℕ) :=
  Nat.pair (top u * 4^t + bot u) (bot u * 4^t - 1)

theorem boost_prim : Primrec₂ boost := Primrec₂.mk <|
  pair_prim.comp (nat_add.comp (nat_mul.comp (top_prim.comp snd) (Box.power_four.comp fst))
    (bot_prim.comp snd)) (nat_sub.comp (nat_mul.comp (bot_prim.comp snd) (Box.power_four.comp fst))
      (const 1))

theorem boost_eq (t u : ℕ) : rat (boost t u) = rat u + 1/4^t := by
  have hp := bot_pos u
  rw [boost,rat_pair,Nat.cast_sub (by have := bot_pos u; exact Nat.mul_pos hp (by positivity)),
    Nat.cast_one,sub_add_cancel,rat_eq]
  push_cast
  field_simp

theorem ComputableReal.lower {z : ℝ} (h : ComputableReal z) : LowerCE z := by
  obtain ⟨q,hq,he⟩ := h
  have ht : ComputablePred (fun p : ℕ × ℕ => rat (boost p.2 p.1) < rat (q p.2)) :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_,((boost_prim.comp snd fst).to_comp.pair (hq.comp Computable.snd)),fun _ => Iff.rfl⟩
      rat_lt.computablePred
  apply (re_computable_exists ht).of_eq
  intro u
  constructor
  · rintro ⟨t,ht⟩
    change rat (boost t u) < rat (q t) at ht
    rw [boost_eq] at ht
    linarith only [ht,(abs_le.mp (he t)).2]
  · intro h
    obtain ⟨t,ht⟩ := ((tendsto_order.mp rate).2 ((z-rat u)/2) (by linarith only [h])).exists
    refine ⟨t,?_⟩
    change rat (boost t u) < rat (q t)
    rw [boost_eq]
    linarith only [ht,(abs_le.mp (he t)).1]

namespace Halting

def code (t : ℕ) := Nat.pair (magnitude t) (4^(t+1)-1)

theorem code_prim : Primrec code :=
  pair_prim.comp mag_prim (nat_sub.comp (Box.power_four.comp succ) (const 1))

theorem code_eq (t : ℕ) : rat (code t) = upper t := by
  rw [code,rat_quaternary,pow_succ',upper_ratio]

theorem upper_ce : UpperCE x := by
  have h : PrimrecPred (fun p : ℕ × ℕ => rat (code p.2) < rat p.1) :=
    rat_lt.comp (code_prim.comp snd) fst
  apply (re_exists h).of_eq
  intro u
  simp only [code_eq]
  constructor
  · rintro ⟨t,ht⟩
    exact (upper_bound t).trans_lt ht
  · intro hu
    exact ((tendsto_order.mp convergence).2 _ hu).exists

def trial (e t : ℕ) :=
  Nat.pair (top (code t) * 4^(e+2) - bot (code t)) (bot (code t)*4^(e+2)-1)

theorem trial_prim : Primrec₂ trial := by
  have hp : Primrec (fun z : ℕ × ℕ => 4^(z.1+2)) :=
    Box.power_four.comp (nat_add.comp fst (const 2))
  have h := bot_prim.comp (code_prim.comp (snd (α:=ℕ)))
  exact Primrec₂.mk <| pair_prim.comp
    (nat_sub.comp (nat_mul.comp (top_prim.comp (code_prim.comp snd)) hp) h)
    (nat_sub.comp (nat_mul.comp h hp) (const 1))

theorem trial_eq (e t : ℕ) : rat (trial e t) = upper t - 1/4^(e+2) := by
  have hp := bot_pos (code t)
  have h₀ : (1:ℝ) / 4^(e+2) ≤ upper t := by
    refine le_trans ?_ (lower_bound.trans (upper_bound t))
    have he : (4:ℝ)^2 ≤ 4^(e+2) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [he])
  have hl : bot (code t) ≤ top (code t) * 4^(e+2) := by
    rw [← code_eq,rat_eq,div_le_div_iff₀ (by positivity) (by positivity),one_mul] at h₀
    exact_mod_cast h₀
  rw [trial,rat_pair,Nat.cast_sub hl,Nat.cast_sub (Nat.mul_pos hp (by positivity)),Nat.cast_one,
    sub_add_cancel,← code_eq,rat_eq]
  push_cast
  field_simp

theorem not_lower_ce : ¬ LowerCE x := by
  intro h
  have ht : REPred (fun p : ℕ × ℕ => rat (trial p.1 p.2) < x) :=
    re_precompose h trial_prim.to_comp
  have hex (e : ℕ) : ∃ t, rat (trial e t) < x := by
    obtain ⟨t,hu⟩ := ((tendsto_order.mp convergence).2 (x+1/4^(e+2))
      (lt_add_of_pos_right _ (by positivity))).exists
    exact ⟨t,by rw [trial_eq]; linarith only [hu]⟩
  obtain ⟨t,hc,hs⟩ := re_choice ht hex
  apply halt_complete.undecidable
  apply ComputablePred.computable_of_manyOneReducible
    (q := fun d : ℕ => d ≠ 0) _ (Primrec.eq.comp Primrec.id (const 0)).not.computablePred
  refine ⟨_,digit_prim.to_comp.comp hc Computable.id,?_⟩
  intro e
  constructor
  · intro he hd
    have hh : rat (trial e (t e)) < x := hs e
    rw [trial_eq] at hh
    have hv := future he hd
    have h₄ : (1:ℝ) / 4^(e+2) ≤ 1/4^(e+1) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    linarith only [hh,hv,h₄]
  · intro hd
    exact Classical.byContradiction (fun he => hd ((digit_zero e).mp he (t e)))

theorem uncomputable : ¬ ComputableReal x := fun h => not_lower_ce h.lower

end Halting
end
end RankUniversal.Tape
