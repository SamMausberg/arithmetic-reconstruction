import Arithmetic.Rank.Machines.RankTapeUpper

/-!
Two classifications. On the unit interval the finite normalized limits
of exact primitive-recursive spectra are the limit-computable reals.
For 0 ≤ x < 1, asking additionally for eventual antitonicity gives
precisely the right-c.e. reals.
-/
namespace RankUniversal.Tape
open Filter Primrec Graphs Graphs.Strict
open Calendar (prime prime_prim FieldAt)
open scoped Topology
noncomputable section

def scaledDifference (a : ℕ) (b m : ℕ) := Nat.pair
  ((top a * bot b - top b * bot a) * 4^m) (bot a * bot b - 1)

theorem scaledDifference_prim (a : ℕ) : Primrec₂ (scaledDifference a) := by
  have h : Primrec (fun p : ℕ × ℕ => bot p.1) := bot_prim.comp fst
  exact Primrec₂.mk <| pair_prim.comp (nat_mul.comp (nat_sub.comp
      (nat_mul.comp (const (top a)) h)
      (nat_mul.comp (top_prim.comp fst) (const (bot a)))) (Box.power_four.comp snd))
    (nat_sub.comp (nat_mul.comp (const (bot a)) h) (const 1))

theorem scaledDifference_eq (a b m : ℕ) :
    rat (scaledDifference a b m) = max 0 (4^m * (rat a-rat b)) := by
  have hp := bot_pos a
  have hq := bot_pos b
  rw [scaledDifference,rat_pair,Nat.cast_sub (Nat.mul_pos hp hq),Nat.cast_one,
    sub_add_cancel,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  by_cases h : rat b ≤ rat a
  · have hn : top b * bot a ≤ top a * bot b := by
      rw [rat_eq,rat_eq,div_le_div_iff₀ (by positivity) (by positivity)] at h
      exact_mod_cast h
    rw [max_eq_right (mul_nonneg (by positivity) (sub_nonneg.mpr h)),Nat.cast_sub hn,
      rat_eq,rat_eq]
    push_cast
    field_simp
  · have hn : top a * bot b ≤ top b * bot a := by
      have he := le_of_not_ge h
      rw [rat_eq,rat_eq,div_le_div_iff₀ (by positivity) (by positivity)] at he
      exact_mod_cast he
    rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (le_of_not_ge h))),Nat.sub_eq_zero_of_le hn,Nat.cast_zero,
      zero_mul,zero_div]

theorem Effective.nonnegative_gaps {g : GraphInput} (h : Effective.{0} g) :
    ∃ a, Primrec a ∧ ∀ i, rat (a i) = max 0 (gap g i) := by
  obtain ⟨q,hq,he⟩ := h
  refine ⟨fun i => scaledDifference (q 0) (q (prime i)) (prime i),
    (scaledDifference_prim _).comp (hq.comp prime_prim) prime_prim,?_⟩
  intro i
  rw [gap,he ℚ 0,he (FieldAt i) (prime i),scaledDifference_eq]

def Spectrum (g : GraphInput) (x : ℝ) :=
  Effective.{0} g ∧ (∀ (K : Type) [Field K], Attained K g) ∧ Tendsto (gap g) atTop (𝓝 x)

theorem classification {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    LimitReal x ↔ ∃ g, Spectrum g x := by
  constructor
  · intro h
    obtain ⟨g,hg,_,ha,hl⟩ := (characterize hx').mp h
    exact ⟨g,hg,ha,hl⟩
  · rintro ⟨g,hg,_,hl⟩
    obtain ⟨q,hq,he⟩ := hg.nonnegative_gaps
    have hm := (tendsto_const_nhds (x:=(0:ℝ))).max hl
    rw [max_eq_right hx] at hm
    exact ⟨q,hq.to_comp,hm.congr' (Eventually.of_forall (fun n => (he n).symm))⟩

def Falling (g : GraphInput) :=
  ∃ n, ∀ i ≥ n, ∀ j ≥ i, gap g j ≤ gap g i

theorem decreasing {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (h : UpperCE x) :
    ∃ g, Spectrum g x ∧ Falling g := by
  obtain ⟨c,hc⟩ := semidecide h
  have hh : Decreasing.Tests c x := hc
  let a := Decreasing.meshCode c
  have h₁ := Decreasing.meshCode_prim c
  have h₂ := Decreasing.meshCode_lt c
  have he := Decreasing.eventual hh hx hx'
  have ha : Mesh x a := ⟨h₁,h₂,(Decreasing.tendsto hh hx hx').congr' (he.mono (fun _ h => h.symm))⟩
  obtain ⟨g,B,f,hg⟩ := sample.{0} h₁ h₂
  refine ⟨g,⟨hg.effective h₁ h₂,hg.attained,hg.limit ha⟩,?_⟩
  obtain ⟨n,hn⟩ := eventually_atTop.1 ((hg.unbounded.comp primes_tendsto).eventually he)
  refine ⟨n,?_⟩
  intro i hi j hj
  rw [hg.scaled,hg.scaled]
  exact (hn j (hi.trans hj)).trans_le
    (((Decreasing.anti c) (hg.clock ((Nat.nth_strictMono Nat.infinite_setOf_prime).monotone hj))).trans_eq
      (hn i hi).symm)

theorem decreasing_converse {x : ℝ} (hx : 0 ≤ x) {g : GraphInput}
    (h : Spectrum g x) (hf : Falling g) : UpperCE x := by
  obtain ⟨q,hq,he⟩ := h.1.nonnegative_gaps
  obtain ⟨n,hn⟩ := hf
  have hl := h.2.2
  have hm := (tendsto_const_nhds (x:=(0:ℝ))).max hl
  rw [max_eq_right hx] at hm
  have hp : PrimrecPred (fun p : ℕ × ℕ => rat (q (p.2+n)) < rat p.1) :=
    rat_lt.comp (hq.comp (nat_add.comp snd (const n))) fst
  apply (re_exists hp).of_eq
  intro u
  simp only [he]
  constructor
  · rintro ⟨t,ht⟩
    have hb : x ≤ gap g (t+n) :=
      le_of_tendsto hl ((eventually_ge_atTop (t+n)).mono
        (fun i hi => hn (t+n) (by omega) i hi))
    exact (hb.trans (le_max_right _ _)).trans_lt ht
  · intro hu
    obtain ⟨t,ht⟩ := eventually_atTop.1 ((tendsto_order.mp hm).2 _ hu)
    exact ⟨t,ht (t+n) (by omega)⟩

theorem upper_classification {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    UpperCE x ↔ ∃ g, Spectrum g x ∧ Falling g :=
  ⟨decreasing hx hx',fun ⟨_,h,hf⟩ => decreasing_converse hx h hf⟩

end
end RankUniversal.Tape
