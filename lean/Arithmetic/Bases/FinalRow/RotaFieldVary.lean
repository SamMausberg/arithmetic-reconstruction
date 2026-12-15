import Arithmetic.Bases.FinalRow.RotaFieldFlat

/-!
# Nonconstant profiles and varying columns

For a profile with four equal entries t and one exceptional entry 1,
each full opposite column whose ratios vary on the four positions must
have the reciprocal profile, with the exception in the same position.
-/
open Matrix Finset
open scoped Classical

noncomputable section
namespace Rota.Field5.Two

variable {K : Type*} [Field K] {X Y : Frame K}

theorem scalar_ne (h2 : (2 : K) = 0) {t p q m : K}
    (ht : t ≠ 1) (hp : p ≠ 0) (hm : m ≠ 0) (hq : t * q = 1) :
    q * (t + m * (p * t + p)) ≠ 1 := by
  intro he
  have hn : q ≠ 0 := right_ne_zero_of_mul (hq.trans_ne one_ne_zero)
  have ht' : t + 1 ≠ 0 := mt (add_zero_iff h2 t 1).mp ht
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero hn hm) hp) ht'
  linear_combination he - hq

theorem scalar_eq (h2 : (2 : K) = 0) {t p q m : K}
    (hq : t * q = 1) (hne : q ≠ p) (hi : p * t * (1 + m * (q + p)) = 1) :
    q * (t + m * (p * t + p)) = q := by
  have ht : t ≠ 0 := left_ne_zero_of_mul (hq.trans_ne one_ne_zero)
  have hp : p * t ≠ 1 := by
    intro he
    exact hne (mul_left_cancel₀ ht (hq.trans (by rw [← he, mul_comm])))
  have hm : m * p = 1 := by
    rw [← add_zero_iff h2]
    have hn := mt (add_zero_iff h2 _ _).mp hp
    apply ((mul_eq_zero (b := p * t + 1)).mp ?_).resolve_right hn
    linear_combination hi - (m * p) * hq + h2
  linear_combination q * (t + 1) * hm + q * t * h2

variable (h2 : (2 : K) = 0) (ht : Twisted X Y) {a : Idx} (ha : Solid (X.x a))
include h2 ht ha

theorem vary_product {b i k : Idx} {t p : K}
    (hp : Pattern (X.profile a) i t) (hki : k ≠ i) (hk : ratio X Y a b k ≠ p)
    (hz : ∀ j, j ≠ i → j ≠ k → ratio X Y a b j = p) :
    ratio X Y a b i = p * t ∧ t * ratio X Y a b k = 1 := by
  obtain ⟨j, hji, hjk, _⟩ := avoid_three i k k
  obtain ⟨l, hli, hlk, hlj⟩ := avoid_three i k j
  have he := equal_complement h2 ht ha ((hp.2.2 _ hki).trans (hp.2.2 _ hji).symm)
    (b := b) (show ratio X Y a b k ≠ ratio X Y a b j from by rw [hz j hji hjk]; exact hk)
    i l hki.symm hji.symm hlk hlj
  rw [hp.2.1, mul_one, hp.2.2 _ hli, hz _ hli hlk] at he
  refine ⟨he, ?_⟩
  have hs := total_two_off h2 (z := fun j ↦ X.profile a j * ratio X Y a b j)
    (p := t * p) hki.symm (fun d hdi hdk ↦ by dsimp only; rw [hp.2.2 _ hdi, hz d hdi hdk])
  dsimp only at hs
  rw [hp.2.1, hp.2.2 _ hki, he, show total (fun j ↦ X.profile a j * ratio X Y a b j) = 1 from ratio_dot h2 ht ha b] at hs
  linear_combination -hs - (p * t) * h2

theorem vary_pattern {b i : Idx} {t : K} (hp : Pattern (X.profile a) i t)
    (hb : Solid (Y.x b)) (hv : Varies (ratio X Y a b) i) :
    ∃ q, t * q = 1 ∧ Pattern (Y.profile b) i q := by
  obtain ⟨k, p, hki, hk, hz⟩ := ratio_vary h2 ht ha hp hb hv
  obtain ⟨hi, hq⟩ := vary_product h2 ht ha hp hki hk hz
  obtain ⟨j, hji, hjk, _⟩ := avoid_three i k k
  have hpn := ratio_ne h2 ht ha hb j
  rw [hz j hji hjk] at hpn
  obtain ⟨m, hm, hl⟩ := slope h2 ht ha
  have hsum := total_two_off h2 hki.symm hz
  rw [hi] at hsum
  let q := ratio X Y a b k
  have hwk : weight X Y a b k = t + m * (p * t + p) := by
    rw [weight_law h2 hl, hp.2.2 _ hki, hsum]
    linear_combination m * ratio X Y a b k * h2
  have hwi : weight X Y a b i = 1 + m * (q + p) := by
    rw [weight_law h2 hl, hp.2.1, hsum, hi]
    unfold q
    linear_combination m * p * t * h2
  have hpk : Y.profile b k = q * (t + m * (p * t + p)) := by
    rw [ratio_profile h2 ht ha, hwk]
  have hkn : Y.profile b k ≠ 1 := by
    rw [hpk]
    exact scalar_ne h2 hp.1 hpn hm hq
  obtain ⟨d, r, hr⟩ := (profile_shape h2 ht.swap hb ⟨a, ha⟩).resolve_left
    (fun hs ↦ hkn (hs k))
  have hdk : d ≠ k := fun e ↦ hkn (e ▸ hr.2.1)
  have hmajor : Major (ratio X Y a b) p := by
    have hc : #((univ.erase i).erase k) = 3 := by
      rw [card_erase_of_mem (by simp [hki] : k ∈ (univ.erase i : Finset Idx)),
        card_erase_of_mem (mem_univ i), card5]
    exact hc.ge.trans (level_le (fun l hl' ↦
      hz l (ne_of_mem_erase (mem_of_mem_erase hl')) (ne_of_mem_erase hl')))
  obtain ⟨_, _, _, hy⟩ := major_profiles h2 ht ha hb hmajor
  have hdi : d = i := by
    by_contra he
    exact hr.avoids hmajor hy (mem_level.mpr (hz d he hdk))
  subst d
  have hone : p * t * (1 + m * (q + p)) = 1 := by
    have he := hr.2.1
    rw [ratio_profile h2 ht ha, hi, hwi] at he
    exact he
  have hrq : r = q := (hr.2.2 k hki).symm.trans (hpk.trans (scalar_eq h2 hq hk hone))
  exact ⟨q, hq, hrq ▸ hr⟩

end Rota.Field5.Two
