import Arithmetic.Rank.Algebraic.RankAlgebraicTrace

/-!
Replace a trace-dual pair by a positive redundant family of twice the
size. The plus and minus columns allow positivity with prescribed sum
without changing the reconstruction identity.
-/
namespace RankAlgebraic.Dual
open Module Algebra
noncomputable section
variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [Nonempty ι]

def pair (x y : K) (z : Bool) := if z then x+y else x-y

theorem pair_dot (x y z v : K) :
    ∑ t : Bool, pair x y t * (pair z v t / 2) = x*z+y*v := by
  simp [pair]
  ring

theorem pair_sum (x y : K) : ∑ t : Bool, pair x y t / 2 = x := by
  simp [pair]
  ring

theorem tr_pair (x y z : K) (q : ℚ) (t : Bool) :
    tr (x * pair y ((q:K)*z) t) = pair (tr (x*y)) ((q:K)*tr (x*z)) t := by
  cases t <;> simp [pair,mul_add,mul_sub,tr_add,tr_sub,mul_left_comm x (q:K),tr_rat]

variable (s : Dual K ι) (t : ι → ℚ) (q : ℚ)

def centre : K := ∑ i, (t i:K)*s.d i
def bump (i : ι) : K := (s.b i-(t i:K))/(q:K)

local notation "count" => (Fintype.card ι:K)

omit [Nonempty ι] in
theorem centre_tr (x : K) :
    tr (x * s.centre t) = ∑ i, (t i:K)*tr (x*s.d i) := by
  unfold centre
  simp only [Finset.mul_sum,tr_sum,mul_left_comm x (_:K),tr_rat]

theorem sum_uniform (x : K) : ∑ _i : ι, x*(1/count) = x := by
  have hc : count ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := ι)).ne'
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

theorem spread_formula (hq : q ≠ 0) (f : ι → K) (x : K)
    (hx : x = ∑ i, (t i:K)*f i) :
    ∑ p : ι × Bool, pair x ((q:K)*f p.1) p.2 *
      (pair (1/count) (s.bump t q p.1) p.2 / 2) = ∑ i, f i * s.b i := by
  have hq' : (q:K) ≠ 0 := by exact_mod_cast hq
  rw [Fintype.sum_prod_type]
  simp only [pair_dot]
  rw [Finset.sum_add_distrib,sum_uniform,hx,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold bump
  field_simp
  ring

def spread (hq : q ≠ 0) : Dual K (ι × Bool) where
  b p := pair (1/count) (s.bump t q p.1) p.2 / 2
  d p := pair (s.centre t) ((q:K)*s.d p.1) p.2
  expand x := by
    simp only [tr_pair]
    exact (s.spread_formula t q hq _ _ (s.centre_tr t x)).trans (s.expand x)
  unit := by
    refine Eq.trans ?_ s.unit
    simp only [mul_comm _ (pair (s.centre t) _ _),mul_comm (s.b _) _]
    exact s.spread_formula t q hq s.d _ rfl

theorem spread_sum (hq : q ≠ 0) : ∑ p, (s.spread t q hq).b p = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [spread,pair_sum]
  have hc : count ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := ι)).ne'
  simp [hc]

end
end RankAlgebraic.Dual
