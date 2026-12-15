import Arithmetic.Rank.Comparisons.RankHomFinite
import Arithmetic.Rank.Comparisons.RankHomPrime

/-!
Exact characteristic classification. At characteristic-zero success
the prime successes are precisely co-RE sets. At characteristic-zero
failure they are precisely finite sets.
-/
namespace RankHom
open RankUniversal RankUniversal.Calendar Filter
open RankIneq.Triples

namespace Finite

def support (n : ℕ) (P : ℕ → ℕ → Bool) : Support :=
  (((List.range n) ×ˢ (List.range n)).filter fun p => P p.1 p.2).map fun p => (0,p)

def exampleCode (m : ℕ) : Code :=
  (m+1,support (m+1) (fun i j => decide (i=j ∧ i≠0)),support (m+1) (fun i j => decide (i≠j)))

theorem bit (K : Type*) [Field K] (n : ℕ) (P : ℕ → ℕ → Bool)
    (t : Fin 3) (i j : Fin n) :
    cast K (decode n (support n P)) t i j =
      if t = 0 ∧ P i j = true then 1 else 0 := by
  rw [cast_decode]
  have he : 0 = t.val ↔ t = 0 := eq_comm.trans Fin.val_eq_zero_iff
  simp [support,List.mem_product,i.isLt,j.isLt,he,and_comm]

theorem dominance (K : Type*) [Field K] (m : ℕ) :
    Dominates K (exampleCode m) ↔ (m:K) = 0 := by
  have hA : cast K (first (exampleCode m)) = single (partialId K m) := by
    funext t; ext i j
    simp only [first,exampleCode,bit]
    by_cases ht : t = 0 <;> by_cases h : i = j <;>
      simp [single,ht,h,partialId,Fin.val_inj,Fin.val_eq_zero_iff]
  have hB : cast K (second (exampleCode m)) = single (off K m) := by
    funext t; ext i j
    simp only [second,exampleCode,bit]
    by_cases ht : t = 0 <;> by_cases h : i = j <;>
      simp [single,ht,h,off,Fin.val_inj]
  rw [Dominates,hA,hB,order,partial_rank,off_rank]

end Finite

theorem prime_upper (s : Code) :
    REPred (fun n => ¬ Dominates (FieldAt n) s) :=
  (RankIneq.prime_upper (binary s)).of_eq fun n => not_congr (binary_spec (FieldAt n) s)

theorem spreads (s : Code) (h : ¬ Dominates ℚ s) :
    ∀ᶠ n in atTop, ¬ Dominates (FieldAt n) s := by
  have h₀ : ¬ RankIneq.Holds ℚ (binary s) := (not_congr (binary_spec ℚ s)).mpr h
  filter_upwards [RankIneq.spreads h₀] with n hn
  exact (not_congr (binary_spec (FieldAt n) s)).mp hn

theorem same_characteristic (s : Code) (K L : Type*) [Field K] [Field L] (m : ℕ)
    [CharP K m] [CharP L m] : Dominates K s ↔ Dominates L s := by
  rw [← binary_spec,← binary_spec]
  exact RankIneq.char_only (p := m) _

theorem classification (P : ℕ → Prop) (Q : Prop) :
    (∃ s : Code, (∀ n, Dominates (FieldAt n) s ↔ P n) ∧ (Dominates ℚ s ↔ Q)) ↔
    (REPred (fun n => ¬ P n) ∧ (¬Q → ∀ᶠ n in atTop, ¬P n)) := by
  constructor
  · rintro ⟨s,hs,h₀⟩
    refine ⟨(prime_upper s).of_eq (fun n => not_congr (hs n)),fun h => ?_⟩
    filter_upwards [spreads s ((not_congr h₀).mpr h)] with n hn
    exact (not_congr (hs n)).mp hn
  · rintro ⟨hr,hf⟩
    by_cases h : Q
    · obtain ⟨s,h₀,hs⟩ := primes.{0} hr
      exact ⟨s,fun n => (hs n (FieldAt n)).trans not_not,iff_of_true (h₀ ℚ) h⟩
    · obtain ⟨m,hm,hs⟩ := avoid (hf h)
      refine ⟨Finite.exampleCode m,fun n => ?_,?_⟩
      · rw [Finite.dominance,CharP.cast_eq_zero_iff (FieldAt n) (prime n)]
        exact not_iff_not.mp (hs n)
      · rw [Finite.dominance,CharP.cast_eq_zero_iff ℚ 0,zero_dvd_iff]
        exact iff_of_false hm h

end RankHom
