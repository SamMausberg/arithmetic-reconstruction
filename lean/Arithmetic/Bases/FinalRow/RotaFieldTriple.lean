import Arithmetic.Bases.FinalRow.RotaFieldIndex

/-!
# Three equal normalized ratios

A divided-difference calculation bounds the number of distinct ratios.
The common slope then forces both projector diagonals to agree on each
level of size at least three.
-/
open Matrix Finset
open scoped Classical

noncomputable section
namespace Rota.Field5.Two

variable {K : Type*} [Field K] {X Y : Frame K}

theorem cubic_triple (h2 : (2 : K) = 0) {z r : Vec K} {s m : K}
    (hc : Cross z r s) (hm : m ≠ 0) (hr : ∀ i, r i = m * (z i + total z))
    {i j k : Idx} (hij : z i ≠ z j) (hik : z i ≠ z k) (hjk : z j ≠ z k) :
    z i + z j + z k = total z := by
  have he (a b : Idx) (hne : z a ≠ z b) :
      m * (z a ^ 2 + z a * z b + z b ^ 2 + total z * (z a + z b) + total z) + s = 0 := by
    apply ((mul_eq_zero (a := z a - z b)).mp ?_).resolve_left (sub_ne_zero.mpr hne)
    have hh := hc a b
    rw [hr a, hr b] at hh
    linear_combination hh
  rw [← add_zero_iff h2]
  apply ((mul_eq_zero (a := m * (z j - z k))).mp ?_).resolve_left (mul_ne_zero hm (sub_ne_zero.mpr hjk))
  linear_combination he i j hij - he i k hik

theorem major_by_triples (h2 : (2 : K) = 0) {z : Vec K}
    (ht : ∀ i j k, z i ≠ z j → z i ≠ z k → z j ≠ z k → z i + z j + z k = total z) :
    ∃ p, Major z p := by
  by_contra! hn
  have h (p : K) : #(level z p) ≤ 2 := Nat.le_of_lt_succ (lt_of_not_ge (hn p))
  let i : Idx := 0
  obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card ((h (z i)).trans_lt
    (by rw [card5]; decide : 2 < #(univ : Finset Idx)))
  have hij : z i ≠ z j := Ne.symm (mt mem_level.mpr hj)
  have hu : #(level z (z i) ∪ level z (z j)) < #(univ : Finset Idx) := by
    rw [card5]
    have hc := card_union_le (level z (z i)) (level z (z j))
    have hi := h (z i)
    have hj' := h (z j)
    omega
  obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card hu
  simp only [mem_union, mem_level, not_or] at hk
  have hik := Ne.symm hk.1
  have hjk := Ne.symm hk.2
  have hij' : i ≠ j := fun e ↦ hij (congrArg z e)
  have hik' : i ≠ k := fun e ↦ hik (congrArg z e)
  have hjk' : j ≠ k := fun e ↦ hjk (congrArg z e)
  obtain ⟨l, m, hlm, hli, hlj, hlk, hmi, hmj, hmk, he⟩ := five_split hij' hik' hjk'
  have hc := ht i j k hij hik hjk
  have hsum := total_complement (z := z) hij' hik' hjk' hlm he
  have hsame : z l = z m := by
    rw [← add_zero_iff h2]
    linear_combination -hc - hsum
  have ho (d : Idx) (hld : l ≠ d) (hmd : m ≠ d) : z d ≠ z l := by
    intro hd
    exact hn (z l) (card_three_le (mem_level.mpr rfl) (mem_level.mpr hsame.symm)
      (mem_level.mpr hd) hlm hld hmd)
  have hc' := ht i j l hij (ho i hli hmi) (ho j hlj hmj)
  exact ho k hlk hmk (by linear_combination hc - hc')

variable (h2 : (2 : K) = 0) (ht : Twisted X Y) {a b : Idx} (ha : Solid (X.x a))
include h2 ht ha

theorem ratio_major (b : Idx) : ∃ p, Major (ratio X Y a b) p := by
  obtain ⟨m, hm, hl⟩ := slope h2 ht ha
  obtain ⟨s, hs⟩ := ratio_cross h2 ht ha b
  exact major_by_triples h2 fun _ _ _ ↦ cubic_triple h2 (s := s) hs hm (hl b)

theorem profile_level (hb : Solid (Y.x b)) {p : K} (hp : Major (ratio X Y a b) p)
    {i j : Idx} (hi : ratio X Y a b i = p) (hj : ratio X Y a b j = p) :
    X.profile a i = X.profile a j ∧ Y.profile b i = Y.profile b j := by
  obtain ⟨m, _, hl⟩ := slope h2 ht ha
  have he (d e : Idx) (hde : ratio X Y a b d = ratio X Y a b e) :
      rho X Y a b d = rho X Y a b e := by rw [hl b d, hl b e, hde]
  have hij := hi.trans hj.symm
  have hr := he i j hij
  have other : ∃ k, k ≠ i ∧ k ≠ j ∧ rho X Y a b k ≠ 0 := by
    obtain ⟨k, hk⟩ := rho_nonzero h2 ht ha b
    by_cases hki : k ≠ i ∧ k ≠ j
    · exact ⟨k, hki.1, hki.2, hk⟩
    have hkp : ratio X Y a b k = p := by
      by_cases hki' : k = i
      · exact hki' ▸ hi
      exact (not_not.mp (mt (And.intro hki') hki) : k = j) ▸ hj
    obtain ⟨l, hl', hli, hlj⟩ := avoid_pair hp i j
    exact ⟨l, hli, hlj, (he l k ((mem_level.mp hl').trans hkp.symm)).trans_ne hk⟩
  obtain ⟨k, hki, hkj, hk⟩ := other
  obtain ⟨s, hs⟩ := mix_add h2 ht ha b
  have hc : mix (X.proj a) (Y.proj b) i k = mix (X.proj a) (Y.proj b) j k := by
    rw [hs i k hki.symm, hs j k hkj.symm, hij, hr]
  rw [mix_rat h2 ht ha, mix_rat h2 ht ha] at hc
  have hprofile : X.profile a i = X.profile a j := by
    apply sub_eq_zero.mp
    apply ((mul_eq_zero (a := ratio X Y a b k * rho X Y a b k)).mp ?_).resolve_left
      (mul_ne_zero (ratio_ne h2 ht ha hb k) hk)
    unfold rho at hr ⊢
    linear_combination hc - ratio X Y a b k * X.profile a k * hr +
      ratio X Y a b k * X.profile a k * (X.profile a i - X.profile a j) * h2
  refine ⟨hprofile, ?_⟩
  unfold rho at hr
  have hw : weight X Y a b i = weight X Y a b j := by linear_combination hr - hprofile
  rw [ratio_profile h2 ht ha, ratio_profile h2 ht ha, hij, hw]

theorem major_profiles (hb : Solid (Y.x b)) {p : K} (hp : Major (ratio X Y a b) p) :
    ∃ q r : K, level (ratio X Y a b) p ⊆ level (X.profile a) q ∧
      level (ratio X Y a b) p ⊆ level (Y.profile b) r := by
  obtain ⟨i, hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hp)
  have hf (j : Idx) (hj : j ∈ level (ratio X Y a b) p) :=
    profile_level h2 ht ha hb hp (mem_level.mp hj) (mem_level.mp hi)
  exact ⟨X.profile a i, Y.profile b i, fun j hj ↦ mem_level.mpr (hf j hj).1,
    fun j hj ↦ mem_level.mpr (hf j hj).2⟩

end Rota.Field5.Two
