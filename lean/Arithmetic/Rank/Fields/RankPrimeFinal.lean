import Arithmetic.Rank.Fields.RankPrimeGrowth
import Arithmetic.Rank.Fields.RankPrimeCofinite
import Arithmetic.Rank.Fields.RankPrimeStrict
import Mathlib.FieldTheory.Finite.Basic

/-!
Complete spectra and finite-field transfer. For every fixed graph,
the limiting upper bound through prime characteristics is the
characteristic-zero value.
-/
namespace RankUniversal.Calendar
open Filter Graphs.Strict Postfix
open RankGap.Graph922 (rankSet fractionalHaemers ratios)
noncomputable section

theorem tag_finite (K : Type*) [Field K] [Finite K] {k : ℕ}
    (hk : k+1 < Nat.card K) : Nonempty (Tag K k) := by
  obtain ⟨u,hu⟩ := IsCyclic.exists_generator (α := Kˣ)
  refine ⟨u,u.ne_zero,?_⟩
  intro i hi hik he
  have hp : u^i = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val,he]; rfl)
  have hh := Nat.le_of_dvd hi (orderOf_dvd_of_pow_eq_one hp)
  rw [orderOf_eq_card_of_forall_mem_zpowers hu,Nat.card_units] at hh
  omega

theorem finite_profile {ι κ : Type*} [Fintype ι] {p : Schedule ι} {m : ℕ}
    {q : Machine κ} {f : ι → κ} (r : p.Tracks m q f)
    (K : Type*) [Field K] [CharP K m] [Finite K] {n k : ℕ}
    (hn : n ≤ 2^k) (hk : k+1 < Nat.card K) :
    IsLeast (rankSet K (graph p) n) (offset p*n + (n-width q n 0)) :=
  graphexact r hn (Classical.choice (tag_finite K hk))

theorem below_spreads (x : Input) (h : Below ℚ x) :
    ∀ᶠ n in atTop, Below (FieldAt n) x := by
  filter_upwards [solution_spreads ((below_equations ℚ x).mp h)] with n hn
  exact (below_equations _ _).mpr hn

theorem upper_limit (s : Graphs.GraphInput) {x : ℝ}
    (h : fractionalHaemers ℚ (Graphs.graph s) < x) :
    ∀ᶠ n in atTop, fractionalHaemers (FieldAt n) (Graphs.graph s) < x := by
  let y := fractionalHaemers ℚ (Graphs.graph s)
  have hy : 0 ≤ y := (glb ℚ s).2 (RankGap.Profiles.lower_zero _ _)
  obtain ⟨b,hb⟩ := exists_nat_gt (1/(x-y))
  have hh : 1 < (b:ℝ)*(x-y) := (div_lt_iff₀ (sub_pos.mpr h)).mp hb
  let a := ⌊(b:ℝ)*y⌋₊+1
  have hl : Below ℚ (s,a,b) := by
    change (b:ℝ)*y < (a:ℝ)
    rw [show (a:ℝ) = ⌊(b:ℝ)*y⌋₊ + (1:ℝ) by unfold a; push_cast; rfl]
    exact Nat.lt_floor_add_one _
  have hu : (a:ℝ) < b*x := by
    unfold a
    push_cast
    linarith only [hh,Nat.floor_le (show 0 ≤ (b:ℝ)*y by positivity)]
  filter_upwards [below_spreads _ hl] with n hn
  exact lt_of_mul_lt_mul_left (lt_trans hn hu) (Nat.cast_nonneg b)

theorem complete_example :
    ∃ s : Graphs.GraphInput,
      CompleteTwo (Attained (Graphs.graph s)) ∧
      CompleteTwo (fun n => RationalValue (fractionalHaemers (FieldAt n) (Graphs.graph s))) ∧
      CompleteTwo (fun n => IsAlgebraic ℤ (fractionalHaemers (FieldAt n) (Graphs.graph s))) := by
  obtain ⟨s,x,y,hs⟩ := realize.{0} nonTotal_sigma
  have hr : (fun n => RationalValue (fractionalHaemers (FieldAt n) (Graphs.graph s))) =
      NonTotal := by
    funext n
    have h := hs.at_prime n (FieldAt n)
    exact propext (by rw [h.value]; exact h.rational)
  have ha : (fun n => IsAlgebraic ℤ (fractionalHaemers (FieldAt n) (Graphs.graph s))) =
      NonTotal := by
    funext n
    have h := hs.at_prime n (FieldAt n)
    exact propext (by rw [h.value]; exact h.algebraic)
  refine ⟨s,?_⟩
  rw [hs.attained,hr,ha]
  exact ⟨nonTotal_complete,nonTotal_complete,nonTotal_complete⟩

end
end RankUniversal.Calendar
