import Arithmetic.Rank.Fields.RankPrimeSpecialize
import Mathlib.Algebra.BigOperators.Associated

/-!
The characteristic-zero constraint at a fixed rational baseline.
If the graph attains there then the prime set must be cofinite.
A single scalar inverse equation realizes every such exception set.
-/
namespace RankUniversal.Calendar
open Filter Finset Postfix
open RankGap.Graph922 (rankSet fractionalHaemers ratios)
open Graphs.Strict
noncomputable section

theorem solution_spreads {s : Instance} (h : Solvable ℚ s) :
    ∀ᶠ n in atTop, Solvable (FieldAt n) s := by
  rw [zero_certificate,ringChar.eq ℚ 0] at h
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨M,hM⟩ := eventually_atTop.mp (Specialize.valid hu)
  apply eventually_atTop.mpr
  refine ⟨M,fun n hn => ?_⟩
  rw [zero_certificate,ringChar.eq (FieldAt n) (prime n)]
  exact ⟨u,hM _ (hn.trans ((Nat.nth_strictMono Nat.infinite_setOf_prime).id_le n)),he⟩

theorem constant_spreads {s : Graphs.GraphInput}
    (h : ∀ (K : Type) [Field K], fractionalHaemers K (Graphs.graph s) = 3)
    (he : ZeroAttained (Graphs.graph s)) :
    ∀ᶠ n in atTop, Attained (Graphs.graph s) n := by
  have hs := (low_iff ℚ s).mp ((at_constant ℚ (h ℚ)).mpr he)
  filter_upwards [solution_spreads hs] with n hn
  exact (at_constant _ (h _)).mp ((low_iff _ _).mpr hn)

abbrev inverseCode (a : ℕ) : Instance :=
  (0,1,1,[[[(1,a),(0,0),(4,0),(1,1),(2,0),(3,0)]]])

theorem inverse_iff (K : Type*) [Field K] (a : ℕ) :
    Solvable K (inverseCode a) ↔ (a:K) ≠ 0 := by
  have hmat (i j : Fin 1) : Postfix.matrix (inverseCode a) i j =
      (a : NCPoly.Expr (Fin 1)) * .var 0 + (-1) := by
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i j
    rfl
  constructor
  · rintro ⟨n,hn,X,hX⟩ hz
    have he := hX 0 0
    rw [hmat,NCPoly.eval_add,NCPoly.eval_mul,NCPoly.eval_natCast,NCPoly.eval_var,
      NCPoly.eval_neg,NCPoly.eval_one,←sub_eq_add_neg,sub_eq_zero] at he
    have hm : (a:Matrix (Fin n) (Fin n) K) = 0 := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.natCast_apply,h,hz]
    rw [hm,zero_mul] at he
    have hi := congrArg (fun M : Matrix (Fin n) (Fin n) K => M ⟨0,hn⟩ ⟨0,hn⟩) he
    simp at hi
  · intro h
    refine ⟨1,Nat.one_pos,fun _ => Matrix.of fun _ _ => (a:K)⁻¹,fun i j => ?_⟩
    rw [hmat,NCPoly.eval_add,NCPoly.eval_mul,NCPoly.eval_natCast,NCPoly.eval_var,
      NCPoly.eval_neg,NCPoly.eval_one,←sub_eq_add_neg,sub_eq_zero]
    ext u v
    have hu : u = 0 := Subsingleton.elim _ _
    have hv : v = 0 := Subsingleton.elim _ _
    subst u v
    simp [Matrix.mul_apply,Matrix.natCast_apply,h]

theorem avoid {P : ℕ → Prop} (hp : ∀ᶠ n in atTop, P n) :
    ∃ a : ℕ, a ≠ 0 ∧ ∀ n, ¬prime n ∣ a ↔ P n := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp
  let S := (range N).filter (fun i => ¬P i)
  refine ⟨∏ i ∈ S, prime i,prod_ne_zero_iff.mpr (fun i _ => (prime_prime i).ne_zero),fun n => ?_⟩
  rw [Prime.dvd_finset_prod_iff (prime_prime n).prime]
  have hd (i : ℕ) : prime n ∣ prime i ↔ n = i := by
    rw [Nat.prime_dvd_prime_iff_eq (prime_prime n) (prime_prime i)]
    exact (Nat.nth_strictMono Nat.infinite_setOf_prime).injective.eq_iff
  simp only [hd,S,mem_filter,mem_range]
  by_cases hn : P n
  · simp [hn]
  · simp [hn,show n < N by by_contra! h; exact hn (hN n h)]

def Fixed (s : Graphs.GraphInput) :=
  ∀ (K : Type) [Field K], fractionalHaemers K (Graphs.graph s) = 3

theorem inverse_test (K : Type*) [Field K] (a : ℕ) :
    fractionalHaemers K (Graphs.graph (Graphs.Three.switch (inverseCode a))) ∈
      ratios K (Graphs.graph (Graphs.Three.switch (inverseCode a))) ↔ (a:K) ≠ 0 :=
  (at_constant K (Graphs.Three.switch_value _ _)).symm.trans
    ((switch_iff _ _).trans (inverse_iff K a))

theorem constant_simultaneous (P : ℕ → Prop) (Q : Prop) :
    (REPred P ∧ (Q → ∀ᶠ n in atTop, P n)) ↔
    ∃ s : Graphs.GraphInput, Fixed s ∧ Attained (Graphs.graph s) = P ∧
      (ZeroAttained (Graphs.graph s) ↔ Q) := by
  constructor
  · rintro ⟨hp,hco⟩
    by_cases hq : Q
    · obtain ⟨a,ha,he⟩ := avoid (hco hq)
      refine ⟨Graphs.Three.switch (inverseCode a),fun K _ => Graphs.Three.switch_value _ _,?_,?_⟩
      · funext n
        apply propext
        rw [Attained,inverse_test,ne_eq,CharP.cast_eq_zero_iff (FieldAt n) (prime n)]
        exact he n
      · rw [ZeroAttained,inverse_test]
        exact iff_of_true (by exact_mod_cast ha) hq
    · obtain ⟨s,t,h⟩ := baseline_all.{0} hp
      refine ⟨s,fun K _ => (h K).constant,?_,?_⟩
      · funext n
        apply propext
        rw [Attained,(h (FieldAt n)).attained,ringChar.eq (FieldAt n) (prime n)]
        constructor
        · rintro ⟨a,ha,hp⟩
          have he : n = a := by simpa only [index_prime] using congrArg index ha
          rwa [he]
        · exact fun hn => ⟨n,rfl,hn⟩
      · rw [ZeroAttained,(h ℚ).attained,ringChar.eq ℚ 0]
        exact iff_of_false (fun ⟨n,hn,_⟩ => (prime_prime n).ne_zero hn.symm) hq
  · rintro ⟨s,h,rfl,he⟩
    exact ⟨constant_re s (fun n => h (FieldAt n)),fun hq => constant_spreads h (he.mpr hq)⟩

end
end RankUniversal.Calendar
