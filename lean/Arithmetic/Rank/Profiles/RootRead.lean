import Arithmetic.Rank.Profiles.RootDot

/-! Reading a rank from two opposite orientations in a common complement. -/
namespace RankGap.Decoder
open Module Transfer
noncomputable section

variable {K V T : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup T] [Module K T] [FiniteDimensional K V]

theorem rank_overlap (A : End K V) (z : T →ₗ[K] V) :
    rk z + rk A ≤ finrank K V + rk (A ∘ₗ z) := by
  have hr := (A.domRestrict (LinearMap.range z)).finrank_range_add_finrank_ker
  have ht := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, ← LinearMap.range_comp, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq (LinearMap.range z), Submodule.map_comap_eq] at hr
  have he := Submodule.finrank_mono
    (inf_le_right : LinearMap.range (LinearMap.range z).subtype ⊓ LinearMap.ker A ≤ LinearMap.ker A)
  unfold rk
  omega

theorem cut_rank {p q a : End K V} (z : T →ₗ[K] V)
    {e d : ℕ} (hs : p + q = 1) (ha : rk (a*q) ≤ e) (hb : rk (a ∘ₗ z) ≤ d) :
    rk ((p*a*p) ∘ₗ z) ≤ e+d := by
  have ha' : Near (a*p) a e := by
    rw [Near, rk_symm]
    rwa [show a - a*p = a*q by rw [← show 1-p=q by rw [← hs, add_sub_cancel_left],
      mul_sub, mul_one]]
  have hc := ((ha'.left p).pre z).rank
  rw [mul_assoc]
  apply hc.trans
  rw [Nat.add_comm]
  exact Nat.add_le_add_left ((rk_comp_right p (a ∘ₗ z)).trans hb) _

namespace Split
variable (s : Split K V)

omit [FiniteDimensional K V] in
theorem join_tail (a b : End K V) :
    s.q * s.join a b * s.q = s.q * s.R.rev b * s.q := by
  rw [s.join_eq, mul_add, ← mul_assoc, ← mul_assoc, s.qp, zero_mul, zero_mul,
    zero_add, ← mul_assoc, ← mul_assoc, s.qq, mul_assoc _ s.q s.q, s.qq]

theorem replace_tail {a b c f X : End K V} {e : ℕ}
    (hl : Near (s.join a b) X e) (hr : Near (s.join c f) X e) :
    rk X ≤ rk (s.p*a*s.p + s.q*f*s.q) + 3*e := by
  have ht := (((hl.trans hr.symm).left s.q).right s.q)
  rw [s.join_tail, s.join_tail] at ht
  have hm : Near (s.join a b) (s.join a f) (e+e) := by
    rw [s.join_eq, s.join_eq, Near, add_sub_add_left_eq_sub]
    exact ht
  have ha := (hl.symm.trans hm).rank
  exact ha.trans ((Nat.add_le_add (s.join_rank a f) (by omega)))

theorem read_rank {a b c f X : End K V} (z : T →ₗ[K] V) {e d g : ℕ}
    (ha : rk (a*s.q) ≤ g) (hf : rk (f*s.p) ≤ g)
    (haz : rk (a ∘ₗ z) ≤ d) (hfz : rk (f ∘ₗ z) ≤ d)
    (hl : Near (s.join a b) X e) (hr : Near (s.join c f) X e) :
    rk z + rk X ≤ finrank K V + (2*(g+d)+3*e) := by
  let A := s.p*a*s.p + s.q*f*s.q
  have hm : rk (A ∘ₗ z) ≤ 2*(g+d) := by
    unfold A
    rw [LinearMap.add_comp, two_mul]
    exact (rk_add _ _).trans (Nat.add_le_add (cut_rank z s.pqsum ha haz)
      (cut_rank z ((add_comm _ _).trans s.pqsum) hf hfz))
  have h₁ : rk X ≤ rk A + 3*e := s.replace_tail hl hr
  have h₂ := rank_overlap A z
  omega

end Split
end
end RankGap.Decoder
