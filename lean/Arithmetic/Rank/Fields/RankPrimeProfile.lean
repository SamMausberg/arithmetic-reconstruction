import Arithmetic.Rank.Fields.RankPrimeTransfer
import Arithmetic.Rank.Fields.RankPrimeInteger

/-!
Exact minimum profiles over every infinite field and whenever the field
contains a unit of sufficiently high order. Every field obeys the same
lower bound, including for assignments with a nonzero common residual.
No sparsity assumption is needed for finite attainment.
-/
namespace RankUniversal.Calendar
open RankGap.Graph922 NCPoly Module
noncomputable section
variable {ι κ K : Type*} {p : Schedule ι} {m : ℕ} {q : Machine κ} {f : ι → κ}
  (r : p.Tracks m q f) [Field K] [CharP K m]

include r

theorem polylower {n : ℕ} (X : Polynomial.Letter ι → Matrix (Fin n) (Fin n) K) :
    n - width q n 0 + (Polynomial.decode p (actions X)).loss ≤ NCPoly.rank (matrix p) X := by
  rw [matrix,Polynomial.decoded_rank]
  simpa only [finrank_pi,Fintype.card_fin] using
    (Polynomial.decode p (actions X)).integer_bound r

theorem polyexact {n k : ℕ} (hn : n ≤ 2^k) (t : Tag K k) :
    IsLeast {a | ∃ X : Polynomial.Letter ι → Matrix (Fin n) (Fin n) K,
      a = NCPoly.rank (matrix p) X} (n-width q n 0) := by
  constructor
  · obtain ⟨l,h⟩ := layout q hn
    refine ⟨matrices (Polynomial.encode (actual l t r)),?_⟩
    rw [matrix,Polynomial.encoded_rank p (actual l t r) rfl,System.rawCost,
      read_count,h,System.loss,show (actual l t r).G = ⊤ from rfl,
      finrank_top,Nat.sub_self,Nat.mul_zero,Nat.add_zero,finrank_pi,Fintype.card_fin]
  · rintro _ ⟨X,rfl⟩
    exact (Nat.le_add_right _ _).trans (polylower r X)

theorem prefix_bound {n k : ℕ} (hn : 0 < n) (hk : n ≤ 2^k)
    (X : Polynomial.Letter ι → Matrix (Fin n) (Fin n) K) :
    1-q.reward k ≤ (NCPoly.rank (matrix p) X:ℝ)/n := by
  have hs := (Polynomial.decode p (actions X)).prefix_bound r
    (by simpa [finrank_pi] using hn) (k := k) (by simpa [finrank_pi] using hk)
  rw [matrix,Polynomial.decoded_rank]
  simpa only [System.score,finrank_pi,Fintype.card_fin] using hs

theorem finite_attainment (K : Type*) [Field K] [CharP K m] :
    1-q.value ∈ NCPoly.costs K (matrix p) ↔ q.Quiet := by
  constructor
  · rintro ⟨n,hn,X,hX⟩
    by_contra hq
    have hb := prefix_bound r hn (Nat.lt_two_pow_self (n := n)).le X
    linarith only [hX,hb,q.strict_reward hq n]
  · rintro ⟨k,h⟩
    have he := Polynomial.attained_if_stops p r K k h
    have hl := (Polynomial.profile p r K _).mpr q.value_lub
    rw [hl.unique he.isGLB]
    exact he.1

variable [Fintype ι]

theorem graphlower {n a : ℕ} (ha : a ∈ rankSet K (graph p) n) :
    offset p*n + (n-width q n 0) ≤ a := by
  obtain ⟨c,⟨⟨X,hX⟩,_⟩,hc⟩ := NCPoly.Graph.exact (matrix p) K n
  have hh : n-width q n 0 ≤ c := by
    rw [hX]
    exact (Nat.le_add_right _ _).trans (polylower r X)
  exact (Nat.add_le_add_left hh _).trans (hc.2 ha)

theorem graphexact {n k : ℕ} (hn : n ≤ 2^k) (t : Tag K k) :
    IsLeast (rankSet K (graph p) n) (offset p*n + (n-width q n 0)) :=
  NCPoly.Graph.transfer _ _ (polyexact r hn t)

theorem full_profile (K : Type*) [Field K] [CharP K m] [Infinite K] (n : ℕ) :
    IsLeast (rankSet K (graph p) n) (offset p*n + (n-width q n 0)) := by
  obtain ⟨t⟩ := tag_exists K n
  exact graphexact r (Nat.lt_two_pow_self (n := n)).le t

theorem value (K : Type*) [Field K] [CharP K m] :
    fractionalHaemers K (graph p) = offset p + (1-q.value) :=
  NCPoly.Graph.value _ _ ((Polynomial.profile p r K _).mpr q.value_lub)

theorem attainment (K : Type*) [Field K] [CharP K m] :
    fractionalHaemers K (graph p) ∈ ratios K (graph p) ↔ q.Quiet :=
  (NCPoly.Graph.attained _ _ ((Polynomial.profile p r K _).mpr q.value_lub)).trans
    (finite_attainment r K)

end
end RankUniversal.Calendar
