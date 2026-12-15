import Arithmetic.Rank.Ternary.TriChart

/-!
# Cancellation estimates for square matrices

The defect of a left inverse equals that of the corresponding right
inverse. The proof transports the kernel of ab−1 injectively into
that of ba−1, requiring no invertibility assumption.
-/

namespace RankGap.Ternary.Stable

open Module Transfer Decoder

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {a b z x y : End K V} {d e : ℕ}

theorem difference (h : Near (x-y) 0 d) : Near x y d := h.to_zero

theorem zero_sum (h : Near (x+y) 0 d) : Near x (-y) d := by
  rw [Near,sub_neg_eq_add]
  exact h.to_zero

theorem opposite (h : Near (-x+y) 0 d) : Near x y d := by
  apply Near.symm
  rw [Near,sub_eq_add_neg,add_comm]
  exact h.to_zero

variable [FiniteDimensional K V]

theorem pivot_swap (h : Near (a*b) 1 d) : Near (b*a) 1 d := by
  let P := LinearMap.ker (a*b-1)
  let Q := LinearMap.ker (b*a-1)
  have restore (x : P) : a (b x.val) = x.val :=
    sub_eq_zero.mp (show a (b x.val)-x.val=0 from x.property)
  let B : P →ₗ[K] Q := (b.comp P.subtype).codRestrict Q (by
    intro x
    change b (a (b x.val)) - b x.val = 0
    rw [restore,sub_self])
  have inj : Function.Injective B := by
    intro x y e
    apply Subtype.ext
    rw [←restore x,←restore y]
    exact congrArg a (congrArg Subtype.val e)
  have le : finrank K P ≤ finrank K Q := LinearMap.finrank_le_finrank_of_injective inj
  have e1 := rk_null (a*b-1)
  have e2 := rk_null (b*a-1)
  unfold P Q at le
  unfold Near at h ⊢
  omega

theorem ann_left (h : Near (b*a) 1 d) (g : Near (a*z) 0 e) :
    Near z 0 (d+e) := by
  have u := h.symm.right z
  have v := g.left b
  rw [one_mul,mul_assoc] at u
  rw [mul_zero] at v
  exact u.trans v

theorem ann_right (h : Near (a*b) 1 d) (g : Near (z*a) 0 e) :
    Near z 0 (d+e) := by
  have u := h.symm.left z
  have v := g.right b
  rw [mul_one,←mul_assoc] at u
  rw [zero_mul] at v
  exact u.trans v

theorem diagonal {t u : End K V} {b c : ℕ}
    (h : Near (z + t + u) 1 d) (a : Near t 0 b) (g : Near u 0 c) :
    Near z 1 (d+b+c) := by
  have v := ((Near.refl z).add a).add g
  rw [add_zero,add_zero] at v
  exact (v.symm.trans h).mono (by omega)

theorem carry {s : Split K V} (h : Near a (z*s.p) d) (k : Near b (s.q*y) e) :
    Near (a*b) 0 (d+e) := by
  have v := h.mul k
  rw [mul_assoc,←mul_assoc s.p,s.pq,zero_mul,mul_zero] at v
  exact v

theorem mix {s : Split K V} (x : Value s) {u v : End K V}
    (h : Near a (u*x.pos) d) (k : Near b (x.neg*v) e) :
    Near (a*b) 0 (d+e) := by
  have w := h.mul k
  rw [mul_assoc,←mul_assoc x.pos,x.mixed,zero_mul,mul_zero] at w
  exact w

end RankGap.Ternary.Stable
