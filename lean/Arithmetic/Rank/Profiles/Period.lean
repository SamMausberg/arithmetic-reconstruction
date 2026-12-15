import Arithmetic.Rank.Profiles.FiniteProfile

/-!
# The least eventual period

For a subadditive integral cost with an attaining size k, the eventual
periods of the scaled excess are exactly the nonnegative differences
of attaining sizes. Their positive generator is the gcd of all attaining
sizes. The cost itself may have no period.
-/

namespace Profile

/-- A period on some tail, including the trivial period zero. -/
def TailPeriod (u : ℕ → ℕ) (p : ℕ) : Prop :=
  ∃ b, ∀ n ≥ b, u (n+p) = u n

namespace TailPeriod

variable {u : ℕ → ℕ} {p q : ℕ}

theorem multiple (hp : TailPeriod u p) (l : ℕ) : TailPeriod u (p*l) := by
  obtain ⟨b, hb⟩ := hp
  refine ⟨b, fun n hn => ?_⟩
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, hb _ (by omega), ih]

theorem sub (hp : TailPeriod u p) (hq : TailPeriod u q) : TailPeriod u (p-q) := by
  obtain ⟨b, hb⟩ := hp
  obtain ⟨c, hc⟩ := hq
  refine ⟨max b c, fun n hn => ?_⟩
  by_cases le : q ≤ p
  · rw [← hc (n+(p-q)) (by omega), Nat.add_assoc, Nat.sub_add_cancel le, hb n (by omega)]
  · simp [Nat.sub_eq_zero_of_le (by omega : p ≤ q)]

/-- Euclidean division takes place in the periods even if the cutoffs differ. -/
theorem generator (h : ∃ t, 0 < t ∧ TailPeriod u t) :
    ∃ g, 0 < g ∧ ∀ t, TailPeriod u t ↔ g ∣ t := by
  classical
  let g := Nat.find h
  obtain ⟨hg, per⟩ : 0 < g ∧ TailPeriod u g := Nat.find_spec h
  refine ⟨g, hg, fun t => ⟨fun ht => ?_, ?_⟩⟩
  · apply Nat.dvd_of_mod_eq_zero
    by_contra hn
    have rem : TailPeriod u (t % g) := by
      rw [Nat.mod_eq_sub_div_mul, Nat.mul_comm (t / g)]
      exact ht.sub (per.multiple _)
    exact (Nat.mod_lt t hg).not_ge (Nat.find_min' h ⟨Nat.pos_of_ne_zero hn, rem⟩)
  · rintro ⟨l,rfl⟩
    exact per.multiple l

end TailPeriod

namespace Optimal

variable {a : ℕ → ℕ} {k m : ℕ}

theorem rate_eq (hk : Optimal a k) (hm : Optimal a m) : a m * k = a k * m :=
  le_antisymm (hm.2 k) (hk.2 m)

theorem zero_excess (hk : Optimal a k) (hm : 0 < m) :
    excess a k m = 0 ↔ Optimal a m := by
  constructor
  · intro hz
    have eq := hk.excess_eq m
    rw [hz, Nat.zero_add] at eq
    refine ⟨hm, fun n => Nat.le_of_mul_le_mul_right ?_ hk.1⟩
    calc
      a m * n * k = a m * k * n := by ring
      _ = a k * n * m := by rw [← eq]; ring
      _ ≤ a n * k * m := Nat.mul_le_mul_right _ (hk.2 n)
      _ = a n * m * k := by ring
  · intro h
    simp [excess, hk.rate_eq h]

theorem period (hk : Optimal a k) (ha : Subadd a) (hm : Optimal a m) :
    TailPeriod (excess a k) m := by
  obtain ⟨b, hb⟩ := hm.eventual ha
  refine ⟨b, fun n hn => ?_⟩
  unfold excess
  rw [hb n hn, Nat.add_mul, Nat.mul_add, hk.rate_eq hm]
  omega

/-- One difference of optimal sizes characterizes an eventual period. -/
theorem period_iff (hk : Optimal a k) (ha : Subadd a) (t : ℕ) :
    TailPeriod (excess a k) t ↔ ∃ m, Optimal a m ∧ Optimal a (m+t) := by
  constructor
  · rintro ⟨b,hb⟩
    let m := k*(b+1)
    have pos : 0 < m := Nat.mul_pos hk.1 (Nat.succ_pos _)
    have large : b ≤ m := by
      have := Nat.le_mul_of_pos_left (b+1) hk.1
      dsimp [m]
      omega
    have hz : excess a k m = 0 := by
      apply Nat.sub_eq_zero_of_le
      calc
        a m * k ≤ a k * (b+1) * k := Nat.mul_le_mul_right _ (ha.multiple _ _)
        _ = a k * m := by unfold m; ring
    exact ⟨m, (hk.zero_excess pos).mp hz,
      (hk.zero_excess (by omega : 0 < m+t)).mp ((hb m large).trans hz)⟩
  · rintro ⟨m,h₁,h₂⟩
    simpa using (hk.period ha h₂).sub (hk.period ha h₁)

/-- The first equivalence describes the periods, the second is the
universal property of the gcd, and the third describes all late optima. -/
theorem fundamental_period (hk : Optimal a k) (ha : Subadd a) :
    ∃ g, 0 < g ∧ (∀ t, TailPeriod (excess a k) t ↔ g ∣ t) ∧
      (∀ d, (∀ m, Optimal a m → d ∣ m) ↔ d ∣ g) ∧
      ∃ b, ∀ n ≥ b, Optimal a n ↔ g ∣ n := by
  obtain ⟨g,hg,per⟩ := TailPeriod.generator ⟨k,hk.1,hk.period ha hk⟩
  have divides (m) (hm : Optimal a m) : g ∣ m :=
    (per m).mp (hk.period ha hm)
  have step := (per g).mpr (Nat.dvd_refl g)
  refine ⟨g,hg,per,?_,?_⟩
  · intro d
    constructor
    · intro h
      obtain ⟨m,h₁,h₂⟩ := (hk.period_iff ha g).mp step
      exact (Nat.dvd_add_iff_right (h m h₁)).mpr (h _ h₂)
    · exact fun hd m hm => dvd_trans hd (divides m hm)
  · obtain ⟨b,hb⟩ := step
    obtain ⟨m,hm,hm'⟩ := (hk.period_iff ha (g*(b+1))).mp
      ((per _).mpr ⟨b+1,rfl⟩)
    let r := m + g*(b+1)
    have large : b ≤ r := by
      have := Nat.le_mul_of_pos_left (b+1) hg
      dsimp [r]
      omega
    refine ⟨r, fun n hn => ⟨divides n, fun dn => ?_⟩⟩
    have hr : Optimal a r := hm'
    obtain ⟨l,hl⟩ := Nat.dvd_sub dn (divides r hr)
    have eq : n = r+g*l := by omega
    rw [eq]
    clear eq hl hn dn
    induction l with
    | zero => simpa using hr
    | succ l ih =>
      have pos := hr.1
      rw [Nat.mul_succ, ← Nat.add_assoc, ← hk.zero_excess (by omega : 0 < r + g*l + g)]
      rw [hb _ (by omega)]
      exact (hk.zero_excess (by omega : 0 < r + g*l)).mpr ih

end Optimal
end Profile
