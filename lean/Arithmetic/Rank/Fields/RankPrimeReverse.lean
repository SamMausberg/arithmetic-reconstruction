import Arithmetic.Rank.Fields.RankPrimeApprox
import Arithmetic.Rank.Fields.RankPrimeUpper

/-!
The opposite strictly ordered spectrum. All primes lie strictly below
the rational, attained characteristic-zero value. Thus the endpoint
attainment bit can be selected independently of the prime set.
-/
namespace RankUniversal.Calendar
open RankGap.Graph922 (fractionalHaemers ratios)
noncomputable section

universe u

structure Reverse (s : Graphs.GraphInput) (P : ℕ → Prop) (x : ℕ → ℝ) (c : ℕ) : Prop where
  at_zero : ∀ (K : Type u) [Field K] [CharP K 0], Profile K (Graphs.graph s) (c+3/4) True
  at_prime : ∀ n (K : Type u) [Field K] [CharP K (prime n)],
    Profile K (Graphs.graph s) (x n) (P n)
  increasing : StrictMono x
  bound : ∀ n, 1/4^((prime n).factorial+1) ≤ (c+3/4) - x n ∧
    (c+3/4) - x n ≤ 1/(3*4^(prime n).factorial)
  effective : ∃ f, Primrec₂ f ∧ Approximates f x

theorem reverse {P : ℕ → Prop} (hp : SigmaTwo P) :
    ∃ s x c, Reverse.{u} s P x c := by
  obtain ⟨c,hc⟩ := selects hp
  let b := Search.search c
  let p := masked b
  let x (n : ℕ) := (offset p:ℝ)+(1-(sequence b n).value)
  obtain ⟨s,hs⟩ := Graphs.represents.{u} (graph p)
  refine ⟨s,x,offset p,?_,?_,?_,?_,active_approximation b _⟩
  · intro K _ _
    apply Profile.replace _ (hs K)
    have hq : (silent b).Quiet := by
      refine ⟨1,?_⟩
      rintro (_|j) hj
      · omega
      · exact silent_emit b j
    have ht : (silent b).Sparse := by
      refine fun _ => ⟨1,Nat.one_pos,?_⟩
      rintro (_|j) hj _
      · omega
      · exact silent_emit b j
    rw [show (3:ℝ)/4 = 1-(silent b).value by rw [silent_value]; norm_num]
    exact transfer _ (silent_track b) K (iff_true_intro hq) ht
  · intro n K _ _
    apply Profile.replace _ (hs K)
    exact transfer _ (active_track b (prime_prime n)) K
      ((active_quiet b (prime_prime n)).trans (hc n)) (active_sparse b (prime_prime n))
  · intro i j h
    have hl := active_decreasing b (prime_prime i) (prime_prime j)
      (Nat.nth_strictMono Nat.infinite_setOf_prime h)
    exact add_lt_add_left (sub_lt_sub_left hl 1) _
  · intro n
    have he : ((offset p:ℝ)+3/4) - x n = (active b (prime n)).value - 1/4 := by
      unfold x sequence
      ring
    rw [he]
    exact active_gap b (prime_prime n)

def ZeroAttained {V : Type} [Fintype V] (G : SimpleGraph V) :=
  fractionalHaemers ℚ G ∈ ratios ℚ G

theorem simultaneous (P : ℕ → Prop) (Q : Prop) :
    SigmaTwo P ↔ ∃ k : ℕ, ∃ G : SimpleGraph (Fin k), Attained G = P ∧ (ZeroAttained G ↔ Q) := by
  constructor
  · intro h
    by_cases hq : Q
    · obtain ⟨s,x,c,hs⟩ := reverse.{0} h
      refine ⟨s.1,Graphs.graph s,?_,?_⟩
      · funext n
        apply propext
        have hp := hs.at_prime n (FieldAt n)
        rw [Attained,hp.value]
        exact hp.attained
      · have he := hs.at_zero ℚ
        rw [ZeroAttained,he.value,he.attained]
        exact (iff_true_intro hq).symm
    · obtain ⟨s,x,y,hs⟩ := realize.{0} h
      refine ⟨s.1,Graphs.graph s,hs.attained,?_⟩
      have he := hs.at_zero ℚ
      rw [ZeroAttained,he.value,he.attained]
      exact (iff_false_intro hq).symm
  · rintro ⟨k,G,rfl,_⟩
    exact upper G

end
end RankUniversal.Calendar
