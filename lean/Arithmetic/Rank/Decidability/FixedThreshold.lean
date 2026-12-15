import Arithmetic.Rank.Decidability.RankStrictGrowth
import Arithmetic.Rank.Decidability.RankStrictPair

/-!
# Attainment at any prescribed integer value at least three

Use the reduction at three, adjoining isolated vertices. The shift of the
minimum at size n is exactly k*n. This gives a second proof of Theorem
111.2 and Corollary 111.3, without the finite quotient construction.
-/

universe u
namespace RankUniversal.Graphs.Strict.Fixed
open RankGap.Graph922 Primrec
noncomputable section

def point : GraphInput := (1, [])

variable (K : Type*) [Field K]

theorem point_rank (n : ℕ) : IsLeast (rankSet K (graph point) n) n := by
  let I : Matrix (Fin point.1 × Fin n) (Fin point.1 × Fin n) K := 1
  have unique (i j : Fin point.1) : i = j := Subsingleton.elim (α := Fin 1) i j
  have size : I.rank = n := by simp [I, Matrix.rank_one, point]
  constructor
  · refine ⟨I, ⟨?_, ?_⟩, size⟩
    · intro i a b
      simp [I, Matrix.one_apply]
    · exact fun i j h => (h (unique i j)).elim
  · rintro _ ⟨M, hM, rfl⟩
    have he : M = I := by
      ext ⟨i,a⟩ ⟨j,b⟩
      rw [unique j i, hM.1]
      simp [I, Matrix.one_apply]
    rw [he, size]

theorem point_value : val K point = 1 := by
  apply le_antisymm
  · have h := (glb K point).1
      (show (1 : ℝ) ∈ ratios K (graph point) from
       ⟨1, Nat.one_pos, 1, (point_rank K 1).1, by simp⟩)
    exact h
  · apply (glb K point).2
    rintro _ ⟨n, hn, r, hr, rfl⟩
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn), one_mul]
    exact Nat.cast_le.mpr ((point_rank K n).2 hr)

/-- Adjoin k isolated vertices to an encoded graph. -/
def pad : ℕ → GraphInput → GraphInput
  | 0, s => s
  | k + 1, s => join (pad k s) point

theorem pad_prim (k : ℕ) : Primrec (pad k) := by
  induction k with
  | zero => exact Primrec.id
  | succ k ih => exact join_prim.comp ih (Primrec.const point)

theorem pad_rank (k : ℕ) {s : GraphInput} {n r : ℕ}
    (h : IsLeast (rankSet K (graph s) n) r) :
    IsLeast (rankSet K (graph (pad k s)) n) (r + k*n) := by
  induction k with
  | zero => simpa [pad]
  | succ k ih =>
    rw [pad, Nat.succ_mul, ← add_assoc]
    exact join_profile ih (point_rank K n)

theorem pad_value (k : ℕ) (s : GraphInput) : val K (pad k s) = val K s + k := by
  induction k with
  | zero => simp [pad]
  | succ k ih =>
    rw [pad, sum_value, point_value, ih, Nat.cast_succ, add_assoc]

/-- The promised value and both alternatives for every size. -/
def narrow (s : GraphInput) (b : ℕ) : Prop :=
  val K s = b ∧ ∀ n, 0 < n → ∃ r, IsLeast (rankSet K (graph s) n) r ∧
    (r = b*n ∨ r = b*n + 1)

/-- Attaining a value means that one of the finite ratios equals it. -/
def attained (s : GraphInput) : Prop := val K s ∈ ratios K (graph s)

def family (k : ℕ) (d : Box Unit) (e : ℕ) := pad k (three (signal d e))

theorem family_prim (k : ℕ) (d : Box Unit) : Primrec (family k d) :=
  (pad_prim k).comp (three_prim.comp (signal_prim d))

open scoped Classical in
theorem profile (k : ℕ) (d : Box Unit) (e n : ℕ) (hn : 0 < n) :
    IsLeast (rankSet K (graph (family k d e)) n)
      ((3+k)*n + if WitnessAt K (signal d e) n then 0 else 1) := by
  have h := pad_rank K k (profile_three K (signal d e) hn)
  rw [add_mul, add_right_comm]
  exact h

theorem promise (k : ℕ) (d : Box Unit) (e : ℕ) :
    narrow K (family k d e) (3+k) := by
  constructor
  · rw [family, pad_value, val, value_three, Nat.cast_add, Nat.cast_ofNat]
  · intro n hn
    refine ⟨_, profile K k d e n hn, ?_⟩
    split <;> simp

theorem attainment (k : ℕ) {d : Box Unit} (hd : d.DetectsHalt) (e : ℕ) :
    attained K (family k d e) ↔ Halt e := by
  rw [attained, (promise K k d e).1, ← signal_iff K hd, below_three]
  constructor
  · rintro ⟨n, hn, r, hr, he⟩
    have eq : r = (3+k)*n := by
      have ha := (div_eq_iff (Nat.cast_ne_zero.mpr hn.ne')).mp he.symm
      exact_mod_cast ha
    have hl := (profile K k d e n hn).2 hr
    by_cases hw : WitnessAt K (signal d e) n
    · exact ⟨n, hn, 3*n, (at_three K _ hn).mpr hw, le_rfl⟩
    · rw [if_neg hw] at hl
      omega
  · rintro ⟨n, hn, r, hr, hle⟩
    have hl := (profile_three K (signal d e) hn).2 hr
    have hw : WitnessAt K (signal d e) n := by
      by_contra hnw
      rw [if_neg hnw] at hl
      omega
    have hm := profile K k d e n hn
    rw [if_pos hw, add_zero] at hm
    refine ⟨n, hn, _, hm.1, ?_⟩
    rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

/-- A single primitive recursive family realizes the halting problem at
value 3+k, with the promise and the answer uniform over all fields. -/
theorem uniform (k : ℕ) :
    ∃ f : ℕ → GraphInput, Primrec f ∧ ∀ (L : Type u) [Field L], ∀ e,
      narrow L (f e) (3+k) ∧ (attained L (f e) ↔ Halt e) := by
  obtain ⟨d, hd⟩ := Box.exists_detector
  exact ⟨family k d, family_prim k d, fun L _ e =>
    ⟨promise L k d e, attainment L k hd e⟩⟩

/-- No total decision procedure gives the right answer on every promised input. -/
theorem undecidable (k : ℕ) :
    ¬ ∃ P : GraphInput → Prop, ComputablePred P ∧
      ∀ s, narrow K s (3+k) → (P s ↔ attained K s) := by
  rintro ⟨P, hp, h⟩
  obtain ⟨d, hd⟩ := Box.exists_detector
  apply halt_not_co_re
  apply (re_precompose hp.not.to_re (family_prim k d).to_comp).of_eq
  intro e
  exact not_congr ((h _ (promise K k d e)).trans (attainment K k hd e))

/-- No computable function of the entire input bounds the first witness,
even for graphs on which attainment holds simultaneously over all fields. -/
theorem no_cutoff (k : ℕ) {B : GraphInput → ℕ} (hB : Computable B) :
    ∃ s : GraphInput, ∀ (L : Type u) [Field L],
      narrow L s (3+k) ∧ attained L s ∧
        ∀ n, 0 < n → n ≤ B s →
          IsLeast (rankSet L (graph s) n) ((3+k)*n+1) := by
  obtain ⟨d, hd⟩ := Box.exists_detector
  obtain ⟨e, he, ht⟩ := late hd (time_comp (hB.comp (family_prim k d).to_comp))
  refine ⟨family k d e, fun L _ => ⟨promise L k d e, (attainment L k hd e).mpr he, ?_⟩⟩
  intro n hn hs
  have hw : ¬ WitnessAt L (signal d e) n := fun h => (no_early L ht hn h).not_ge hs
  have hr := profile L k d e n hn
  rw [if_neg hw] at hr
  exact hr

end
end RankUniversal.Graphs.Strict.Fixed
