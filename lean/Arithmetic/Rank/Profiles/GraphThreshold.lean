import Arithmetic.Rank.Profiles.GraphParity

/-! Fractional Haemers bounds at most two are attained at scalar size. -/
namespace RankGap.Profiles
open Graph922 Module Transfer SimpleGraph
noncomputable section

variable {α K : Type*} [Field K] {G : SimpleGraph α} [Fintype α]

theorem on_vertex (i : α) {N r : ℕ} (h : r ∈ rankSet K G N) : N ≤ r := by
  obtain ⟨A,hA,rfl⟩ := h
  have he := rk_codomain (factor A hA i).P
  rwa [rk_vertex,finrank_pi,Fintype.card_fin,factor_size] at he

theorem on_pair {i j : α} (a : Gᶜ.Adj i j) {N r : ℕ} (h : r ∈ rankSet K G N) :
    2*N ≤ r := by
  obtain ⟨A,hA,rfl⟩ := h
  have hh := factor_matches A hA
  have he := (on_edge (show (factor A hA i).apart (factor A hA j) from
    ⟨hh i j a.1 a.2,hh j i a.symm.1 a.symm.2⟩)).1
  rwa [finrank_pi,Fintype.card_fin,factor_size] at he

theorem odd_rank {i : α} (w : Gᶜ.Walk i i) (ho : ¬Even w.length)
    {N r : ℕ} (hn : 0 < N) (h : r ∈ rankSet K G N) :
    1 < w.length ∧ 2*N ≤ r ∧ 2*N ≤ (w.length-1)*(r-2*N) := by
  have hr := on_vertex i h
  obtain ⟨A,hA,rfl⟩ := h
  have he := on_odd (factor_matches A hA) w ho
  rw [factor_size,finrank_pi,Fintype.card_fin] at he
  have hg : 2*N < A.rank := by
    by_contra! bad
    rw [Nat.sub_eq_zero_of_le bad, Nat.mul_zero] at he
    omega
  have hl : 1 < w.length := by
    by_contra! bad
    have hu := he.trans (Nat.mul_le_mul_right _ bad)
    rw [one_mul] at hu
    omega
  rw [Nat.sub_mul,one_mul]
  exact ⟨hl,hg.le,by omega⟩

theorem odd_bound (K : Type*) [Field K] {i : α} (w : Gᶜ.Walk i i) (ho : ¬Even w.length) :
    2 < (2 : ℝ) + 2/((w.length-1:ℕ):ℝ) ∧
      (2 : ℝ) + 2/((w.length-1:ℕ):ℝ) ≤ fractionalHaemers K G := by
  have hl := (odd_rank w ho Nat.one_pos (minimum K G 1).1).1
  have hp : 0 < ((w.length-1:ℕ):ℝ) := by exact_mod_cast (show 0 < w.length-1 by omega)
  refine ⟨by linarith only [div_pos (show (0:ℝ)<2 by norm_num) hp],?_⟩
  apply le_csInf (ratios_nonempty K G)
  rintro _ ⟨n,hn,r,hr,rfl⟩
  obtain ⟨_,hg,he⟩ := odd_rank w ho hn hr
  have hh : (2:ℝ)*n ≤ ((w.length-1:ℕ):ℝ)*((r-2*n:ℕ):ℝ) := by exact_mod_cast he
  rw [Nat.cast_sub hg,Nat.cast_mul,Nat.cast_ofNat] at hh
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hp]
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  apply le_of_mul_le_mul_right _ pn
  rwa [mul_comm _ ((w.length-1:ℕ):ℝ), mul_assoc, sub_mul, div_mul_cancel₀ _ pn.ne']

theorem at_most_two (K : Type*) [Field K] (G : SimpleGraph α) :
    fractionalHaemers K G ≤ 2 ↔ Gᶜ.Colorable 2 := by
  constructor
  · intro h
    apply two_colorable_iff_forall_loop_even.mpr
    intro i w
    by_contra ho
    obtain ⟨ha,hb⟩ := odd_bound K w ho
    exact (ha.trans_le hb).not_ge h
  · intro h
    obtain ⟨r,hr,hg⟩ := colour_upper K h 1
    apply (value_le Nat.one_pos hr).trans
    rw [Nat.cast_one,div_one]
    rw [Nat.mul_one] at hg
    exact_mod_cast hg

theorem two_attained (h : fractionalHaemers K G = 2) :
    2 ∈ rankSet K G 1 := by
  obtain ⟨r,hr,hg⟩ := colour_upper K ((at_most_two K G).mp h.le) 1
  have hh := value_le Nat.one_pos hr
  rw [h,Nat.cast_one,div_one] at hh
  have hc : 2 ≤ r := by exact_mod_cast hh
  rwa [show r = 2 by omega] at hr

end
end RankGap.Profiles

namespace RankGap.Profiles
open Graph922 SimpleGraph

variable {α K : Type*} [Field K] {G : SimpleGraph α} [Fintype α]

theorem below_two (h : fractionalHaemers K G < 2) :
    ∃ r : ℕ, r ≤ 1 ∧ (r:ℝ) = fractionalHaemers K G ∧ r ∈ rankSet K G 1 := by
  have hed : ∀ i j, ¬Gᶜ.Adj i j := by
    intro i j he
    apply h.not_ge
    apply le_csInf (ratios_nonempty K G)
    rintro _ ⟨n,hn,r,hr,rfl⟩
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn)]
    exact_mod_cast on_pair he hr
  cases isEmpty_or_nonempty α with
  | inl emp =>
    have hz : Fintype.card α = 0 := Fintype.card_eq_zero
    obtain ⟨r,hr,hg⟩ := rank_nonempty K G 1
    rw [hz,zero_mul] at hg
    have ht := value_le Nat.one_pos hr
    rw [Nat.eq_zero_of_le_zero hg,Nat.cast_zero,zero_div] at ht
    refine ⟨r,by omega,?_,hr⟩
    rw [Nat.eq_zero_of_le_zero hg,Nat.cast_zero]
    exact le_antisymm (le_csInf (ratios_nonempty K G) (lower_zero K G)) ht
  | inr hai =>
    obtain ⟨i⟩ := hai
    have hc : Gᶜ.Colorable 1 := ⟨⟨fun _ => 0,fun {i j} he => (hed i j he).elim⟩⟩
    obtain ⟨r,hr,hg⟩ := colour_upper K hc 1
    have hu := on_vertex i hr
    have ht := value_le Nat.one_pos hr
    have h1 : r = 1 := by omega
    rw [h1,Nat.cast_one,div_one] at ht
    refine ⟨r,h1.le,?_,hr⟩
    rw [h1,Nat.cast_one]
    apply le_antisymm _ ht
    apply le_csInf (ratios_nonempty K G)
    rintro _ ⟨n,hn,r,hr,rfl⟩
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn), one_mul]
    exact_mod_cast on_vertex i hr

theorem scalar_attainment (h : fractionalHaemers K G ≤ 2) :
    ∃ r : ℕ, r ∈ rankSet K G 1 ∧ fractionalHaemers K G = r := by
  rcases h.eq_or_lt with hh|hh
  · exact ⟨2,two_attained hh, by simpa using hh⟩
  obtain ⟨r,_,he,hr⟩ := below_two hh
  exact ⟨r,hr,he.symm⟩

theorem integer_threshold {m : ℕ} (hv : fractionalHaemers K G = m)
    (hu : fractionalHaemers K G ∉ ratios K G) : 3 ≤ m := by
  by_contra! h
  have hl : fractionalHaemers K G ≤ 2 := by rw [hv]; exact_mod_cast (show m ≤ 2 by omega)
  obtain ⟨r,hr,he⟩ := scalar_attainment hl
  exact hu ⟨1,Nat.one_pos,r,hr,by simpa using he⟩

end RankGap.Profiles
