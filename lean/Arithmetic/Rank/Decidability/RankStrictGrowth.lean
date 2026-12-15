import Arithmetic.Rank.Decidability.RankStrictComplete

/-!
Even among attained graphs of fractional Haemers value three with
minimum fitting ranks in {3N,3N+1}, the first attaining size cannot
have a total computable upper bound. The same graph works over all
fields, including for the lower bound on size.
-/
universe u
namespace RankUniversal.Graphs.Strict
open RankGap.Graph922 Primrec
noncomputable section

variable {d : Box Unit} {k : ℕ → ℕ}

theorem late (hd : d.DetectsHalt) (hk : Computable k) :
    ∃ e, Halt e ∧ (d.closed e).slow.reward (k e) ≤
      (d.closed e).slow.reward (Search.cutoff e) := by
  by_contra! h
  apply halt_not_co_re
  have hp : ComputablePred (fun e =>
      d.numerator e (Search.cutoff e) * 4^(k e) < d.numerator e (k e) * 4^(Search.cutoff e)) := by
    have ht := Search.cutoff_prim.to_comp
    have h₁ := nat_mul.to_comp.comp (d.numerator_prim.to_comp.comp Computable.id ht)
      (Box.power_four.to_comp.comp hk)
    have h₂ := nat_mul.to_comp.comp (d.numerator_prim.to_comp.comp Computable.id hk)
      (Box.power_four.to_comp.comp ht)
    exact ComputablePred.computable_of_manyOneReducible
      ⟨_,h₁.pair h₂,fun _ => Iff.rfl⟩
      ((nat_lt.comp fst snd).computablePred)
  have he : ComputablePred Halt := by
    apply hp.of_eq
    intro e
    have ht : d.numerator e (Search.cutoff e) * 4^(k e) <
        d.numerator e (k e) * 4^(Search.cutoff e) ↔
        (d.closed e).slow.reward (Search.cutoff e) < (d.closed e).slow.reward (k e) := by
      rw [d.reward_eq,d.reward_eq,div_lt_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast Iff.rfl
    rw [ht]
    exact ⟨fun hh => (hd e).mp (hh.trans_le ((d.closed e).slow.error_bound _).1),h e⟩
  exact he.not.to_re

theorem rational_gap {a b r n : ℕ} (hb : 0 < b) (hn : 0 < n)
    (h : b*r < a*n) : 1/((b:ℝ)*n) ≤ (a:ℝ)/b - (r:ℝ)/n := by
  have ht : (b:ℝ)*r + 1 ≤ (a:ℝ)*n := by exact_mod_cast h
  field_simp
  linarith only [ht]

def testTime (B : ℕ → ℕ) (e : ℕ) := Search.cutoff e + B e

theorem time_comp {B : ℕ → ℕ} (hb : Computable B) : Computable (testTime B) :=
  nat_add.to_comp.comp Search.cutoff_prim.to_comp hb

theorem tail_small {B : ℕ → ℕ} {e n : ℕ} (hn : 0 < n) (hb : n ≤ B e) :
    1/(3*4^(testTime B e):ℝ) < 1/((denominator e:ℝ)*n) := by
  have hm : (n:ℝ) < 4^(B e) := by
    exact_mod_cast hb.trans_lt (Nat.lt_pow_self (by decide : 1 < 4))
  apply one_div_lt_one_div_of_lt (by unfold denominator; positivity)
  rw [denominator,Nat.cast_pow,Nat.cast_ofNat,testTime,pow_add]
  have h := mul_lt_mul_of_pos_left hm (by positivity : (0:ℝ) < 4^Search.cutoff e)
  linarith only [h,show (0:ℝ) < 4^Search.cutoff e * 4^(B e) by positivity]

theorem no_early {B : ℕ → ℕ} {e : ℕ} (K : Type*) [Field K]
    (h : (d.closed e).slow.reward (testTime B e) ≤
      (d.closed e).slow.reward (Search.cutoff e)) {n : ℕ} (hn : 0 < n)
    (hr : WitnessAt K (signal d e) n) : B e < n := by
  by_contra! hb
  obtain ⟨r,hr,hl⟩ := hr
  have hp : 0 < denominator e := by unfold denominator; positivity
  have hg := rational_gap hp hn (a := numerator d e) (r := r) hl
  have hv := (glb K (familyGraph d e)).1
    (show (r:ℝ)/n ∈ ratios K (graph (familyGraph d e)) from ⟨n,hn,r,hr,rfl⟩)
  rw [family_value] at hv
  rw [threshold] at hg
  have ht := ((d.closed e).slow.error_bound (testTime B e)).2
  have hs := tail_small hn hb
  linarith only [h,hg,hv,ht,hs]

theorem exceeds {B : ℕ → ℕ} (hB : Computable B) :
    ∃ s : GraphInput, ∀ (K : Type u) [Field K],
      fractionalHaemers K (graph s) = 3 ∧ Low K s ∧
      ∀ n, 0 < n → n ≤ B (Encodable.encode s) →
        IsLeast (rankSet K (graph s) n) (3*n+1) := by
  obtain ⟨d,hd⟩ := Box.exists_detector
  let f (e : ℕ) := three (signal d e)
  let bound (e : ℕ) := B (Encodable.encode (f e))
  have hb : Computable bound :=
    hB.comp (Primrec.encode.comp (three_prim.comp (signal_prim d))).to_comp
  obtain ⟨e,he,ht⟩ := late hd (time_comp hb)
  refine ⟨f e,?_⟩
  intro K _
  refine ⟨value_three _ _,(below_three _ _).mp ((signal_iff _ hd _).mpr he),?_⟩
  intro n hn hs
  have h : ¬WitnessAt K (signal d e) n := fun h => (no_early K ht hn h).not_ge hs
  have h' := profile_three K (signal d e) hn
  rw [if_neg h] at h'
  exact h'

theorem exceeds_vertices {B : ℕ → ℕ} (hB : Computable B) :
    ∃ s : GraphInput, ∀ (K : Type u) [Field K],
      fractionalHaemers K (graph s) = 3 ∧ Low K s ∧
      ∀ n, 0 < n → n ≤ B s.1 → IsLeast (rankSet K (graph s) n) (3*n+1) := by
  obtain ⟨s,h⟩ := exceeds.{u} (hB.comp (Computable.fst.comp (Computable.ofNat GraphInput)))
  exact ⟨s,by simpa only [Denumerable.ofNat_encode] using h⟩

end
end RankUniversal.Graphs.Strict
