import Arithmetic.Rank.Machines.RankTapeCut

/-!
Right-c.e. values have eventually decreasing approximating words. Read a
bounded computation at one rational code per step, round a successful
upper bound upwards and keep the running minimum.
-/
namespace RankUniversal.Tape
open Filter Primrec
open scoped Topology
open Nat.Partrec (Code)
open Nat.Partrec.Code (evaln)
noncomputable section

theorem semidecide {P : ℕ → Prop} (h : REPred P) :
    ∃ c : Code, ∀ n, P n ↔ ∃ t, evaln t c n ≠ none := by
  unfold REPred at h
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp
    (h.map (Computable.const (0:ℕ)).to₂))
  refine ⟨c,?_⟩
  intro n
  have he : (c.eval n).Dom ↔ P n := by
    rw [hc]
    simp [Part.dom_iff_mem,Part.mem_assert_iff]
  rw [← he,Part.dom_iff_mem]
  simp only [Code.evaln_complete]
  constructor
  · rintro ⟨a,t,h⟩
    exact ⟨t,by rw [show evaln t c n = some a from h]; simp⟩
  · rintro ⟨t,ht⟩
    cases hs : evaln t c n with
    | none => contradiction
    | some a => exact ⟨a,t,hs⟩

theorem dense {x y : ℝ} (hx : 0 ≤ x) (hy : x < y) : ∃ u, x < rat u ∧ rat u < y := by
  obtain ⟨k,hk⟩ := ((tendsto_order.mp rate).2 (y-x) (by linarith only [hy])).exists
  let z := x * 4^k
  refine ⟨Nat.pair (⌊z⌋₊+1) (4^k-1),?_⟩
  rw [rat_quaternary,Nat.cast_add,Nat.cast_one,lt_div_iff₀ (by positivity),
    div_lt_iff₀ (by positivity)]
  refine ⟨Nat.lt_floor_add_one _,?_⟩
  have he := Nat.floor_le (show 0 ≤ z by unfold z; positivity)
  rw [div_lt_iff₀ (by positivity)] at hk
  unfold z at *
  linarith only [hk,he]

namespace Decreasing

def offer (c : Code) (t : ℕ) :=
  if evaln t c t.unpair.1 = none then Nat.pair 1 0 else t.unpair.1

theorem offer_prim (c : Code) : Primrec (offer c) :=
  Primrec.ite (Primrec.eq.comp (Code.primrec_evaln.comp
    ((Primrec.id.pair (const c)).pair top_prim)) (const none)) (const _) top_prim

variable {x : ℝ} {c : Code}

def Tests (c : Code) (x : ℝ) := ∀ u, x < rat u ↔ ∃ t, evaln t c u ≠ none

theorem offer_gt (h : Tests c x) (hx : x < 1) (t : ℕ) : x < rat (offer c t) := by
  unfold offer
  split
  · simpa using hx
  · next he => exact (h _).mpr ⟨t,he⟩

theorem offer_hits (h : Tests c x) {u : ℕ} (hu : x < rat u) (k : ℕ) :
    ∃ t ≥ k, offer c t = u := by
  obtain ⟨v,hv⟩ := (h u).mp hu
  let t := Nat.pair u (max k v)
  have he : max k v ≤ t := Nat.right_le_pair _ _
  refine ⟨t,(le_max_left _ _).trans he,?_⟩
  have hf : evaln t c u ≠ none := by
    cases hv' : evaln v c u with
    | none => contradiction
    | some r =>
      have hg : evaln t c u = some r :=
        Code.evaln_mono ((le_max_right _ _).trans he) hv'
      simp [hg]
  rw [offer,show t.unpair.1 = u by simp [t],if_neg hf]

def round (t u : ℕ) := 4^t*top u/bot u+1

theorem round_prim : Primrec₂ round := Primrec₂.mk <| succ.comp
  (nat_div.comp (nat_mul.comp (Box.power_four.comp fst) (top_prim.comp snd)) (bot_prim.comp snd))

theorem round_bound (t u : ℕ) :
    rat u < (round t u:ℝ)/4^t ∧ (round t u:ℝ)/4^t ≤ rat u + 1/4^t := by
  have hb := bot_pos u
  let a := 4^t*top u
  have h₁ : (a:ℝ) < (↑(a/bot u):ℝ)*bot u + bot u :=
    by exact_mod_cast Nat.lt_div_mul_add (a:=a) hb
  have h₂ : (↑(a/bot u):ℝ)*bot u ≤ (a:ℝ) := by exact_mod_cast Nat.div_mul_le_self _ _
  have he : (a:ℝ) = 4^t*(top u:ℝ) := by simp [a]
  rw [he] at h₁ h₂
  rw [rat_eq,show round t u = a/bot u + 1 from rfl,Nat.cast_add,Nat.cast_one]
  constructor
  · field_simp
    linarith only [h₁]
  · field_simp
    linarith only [h₂]

def q (c : Code) : ℕ → ℕ
  | 0 => 1
  | t+1 => min (4*q c t) (round (t+1) (offer c t))

theorem q_prim (c : Code) : Primrec (q c) := by
  have h : Primrec₂ (fun t u : ℕ => min (4*u) (round (t+1) (offer c t))) :=
    Primrec₂.mk <| nat_min.comp (nat_mul.comp (const 4) snd)
      (round_prim.comp (succ.comp fst) ((offer_prim c).comp fst))
  apply (nat_rec₁ 1 h).of_eq
  intro t
  induction t with
  | zero => rfl
  | succ t ih => dsimp only; rw [ih]; rfl

def value (c : Code) (t : ℕ) : ℝ := (q c t:ℝ)/4^t

theorem step (c : Code) (t : ℕ) :
    value c (t+1) = min (value c t) ((round (t+1) (offer c t):ℝ) / 4^(t+1)) := by
  rw [value,q,Nat.cast_min,← min_div_div_right (by positivity),Nat.cast_mul,
    Nat.cast_ofNat,pow_succ',mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0)]
  rfl

theorem anti (c : Code) : Antitone (value c) :=
  antitone_nat_of_succ_le (fun t => by rw [step]; exact min_le_left _ _)

theorem above (h : Tests c x) (hx : x < 1) (t : ℕ) : x < value c t := by
  induction t with
  | zero => simpa [value,q] using hx
  | succ t ih =>
    rw [step]
    exact lt_min ih ((offer_gt h hx t).trans (round_bound _ _).1)

theorem tendsto (h : Tests c x) (hx : 0 ≤ x) (hx' : x < 1) :
    Tendsto (value c) atTop (𝓝 x) := by
  refine tendsto_order.mpr ⟨fun y hy => Eventually.of_forall (fun t => hy.trans (above h hx' t)),?_⟩
  intro y hy
  obtain ⟨u,hu,hu'⟩ := dense hx hy
  obtain ⟨k,hk⟩ := eventually_atTop.1 ((tendsto_order.mp rate).2 (y-rat u)
    (by linarith only [hu']))
  obtain ⟨t,ht,he⟩ := offer_hits h hu k
  filter_upwards [eventually_ge_atTop (t+1)] with i hi
  refine (anti c hi).trans_lt ?_
  rw [step,he]
  exact (min_le_right _ _).trans_lt ((round_bound _ _).2.trans_lt
    (by linarith only [hk (t+1) (by omega)]))

def meshCode (c : Code) (t : ℕ) := min (4^t - 1) (q c t)

theorem meshCode_prim (c : Code) : Primrec (meshCode c) :=
  nat_min.comp (nat_sub.comp Box.power_four (const 1)) (q_prim c)

theorem meshCode_lt (c : Code) (t : ℕ) : meshCode c t < 4^t :=
  (min_le_left _ _).trans_lt (Nat.sub_lt (by positivity) Nat.one_pos)

theorem eventual (h : Tests c x) (hx : 0 ≤ x) (hx' : x < 1) :
    ∀ᶠ t in atTop, (meshCode c t:ℝ)/4^t = value c t := by
  filter_upwards [(tendsto_order.mp (tendsto h hx hx')).2 1 hx'] with t ht
  rw [value,div_lt_iff₀ (by positivity),one_mul] at ht
  have he : q c t < 4^t := by exact_mod_cast ht
  rw [meshCode,min_eq_right (by omega)]
  rfl

end Decreasing
end
end RankUniversal.Tape
