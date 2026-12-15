import Arithmetic.Bases.Types.RotaSageRound

/-!
# Numerical margins for rounded template weights

All estimates after rounding use natural numbers. The pointwise
comparison is between the scaled quantities n times a usage and s times
a slot count. This avoids dividing by rounded quantities.
-/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Dense

variable {k n h H s a m f N : ℕ}

lemma large_bound (hk : 100 ≤ k) (hH : 0 < H) (hn : (k*H)^100 ≤ n) :
    k^20 * H ≤ n := by
  have hk' : 0 < k := by omega
  have hh : H ≤ H^20 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hH (show 1 ≤ 20 by decide)
  calc
    _ ≤ k^20 * H^20 := Nat.mul_le_mul_left _ hh
    _ = (k*H)^20 := (mul_pow _ _ _).symm
    _ ≤ (k*H)^100 := Nat.pow_le_pow_right (Nat.mul_pos hk' hH) (by decide)
    _ ≤ n := hn

lemma scale_large (hk : 100 ≤ k) : 6*k ≤ k^20 := by
  have hk' : 0 < k := by omega
  calc
    6*k ≤ k*k := Nat.mul_le_mul_right _ (by omega)
    _ = k^2 := (sq k).symm
    _ ≤ k^20 := Nat.pow_le_pow_right hk' (by decide)

lemma many_large (hk : 100 ≤ k) (hh : 0 < h) (hn : k^20*h ≤ n)
    (hm : n ≤ 3*k*h*N) : 4*k^17 ≤ N := by
  have hk' : 0 < k := by omega
  have hk2 : 12 ≤ k^2 := by
    rw [sq]
    exact (show 12 ≤ k by omega).trans (Nat.le_mul_of_pos_left _ hk')
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*k*h by positivity)
  calc
    _ = 12*(k^18*h) := by ring
    _ ≤ k^2*(k^18*h) := Nat.mul_le_mul_right _ hk2
    _ = k^20*h := by ring
    _ ≤ 3*k*h*N := hn.trans hm

lemma ample_bound (hk : 100 ≤ k) (hs : 0 < s) (hsn : s ≤ n)
    (hd : n ≤ k*(n-s)) (ha : n ≤ k*a)
    (hq : k^18 * Nat.dist (s*m) (n*a) ≤ s*n) :
    2*k^2*a + n ≤ 2*k^2*m := by
  have hk' : 0 < k := by omega
  have hk2 : 2*k^2 ≤ k^18 := by
    calc
      _ ≤ k*k^2 := Nat.mul_le_mul_right _ (by omega)
      _ = k^3 := by ring
      _ ≤ k^18 := Nat.pow_le_pow_right hk' (by decide)
  have hdist := (Nat.mul_le_mul_right _ hk2).trans hq
  have h1 : 2*k^2*(n*a) ≤ 2*k^2*(s*m) + s*n := by
    have h := Nat.mul_le_mul_left (2*k^2) (Nat.dist_tri_right (s*m) (n*a))
    rw [mul_add] at h
    exact h.trans (Nat.add_le_add_left hdist _)
  have h2 : s*n ≤ k^2*((n-s)*a) :=
    (Nat.mul_le_mul_right n hsn).trans ((Nat.mul_le_mul hd ha).trans_eq (by ring))
  have he := Nat.sub_add_cancel hsn
  have h3 := congrArg (fun z ↦ k^2*(z*a)) he
  dsimp at h3
  rw [add_mul,mul_add] at h3
  apply Nat.le_of_mul_le_mul_left _ hs
  linarith only [h1,h2,h3]

lemma sides_bound (hk : 100 ≤ k) (hn : 0 < n) (hs : s ≤ n)
    (hl : n ≤ k*s) (hd : n ≤ k*(n-s))
    (hm : 4*k^17 ≤ N) (h : Nat.dist (n*f) (s*N) ≤ 2*n) :
    N ≤ 2*k*f ∧ 2*k*f + N ≤ 2*k*N := by
  have hk' : 0 < k := by omega
  have hk17 : k ≤ k^17 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hk' (show 1 ≤ 17 by decide)
  have hN := Nat.mul_le_mul_left n ((Nat.mul_le_mul_left 4 hk17).trans hm)
  have hl' := Nat.mul_le_mul_right N hl
  have hd' := Nat.mul_le_mul_right N hd
  have h₁ := Nat.mul_le_mul_left k
    ((Nat.dist_tri_right (n*f) (s*N)).trans (Nat.add_le_add_left h _))
  have h₂ := Nat.mul_le_mul_left k
    ((Nat.dist_tri_right' (n*f) (s*N)).trans (Nat.add_le_add_left h _))
  have he := congrArg (fun z ↦ k*z*N) (Nat.sub_add_cancel hs)
  dsimp at he
  rw [mul_add,add_mul] at he
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hn
    linarith only [hN,hl',h₁]
  · apply Nat.le_of_mul_le_mul_left _ hn
    linarith only [hN,hd',h₂,he]

lemma near_bound {α : Type*} (X : Finset α) (g : α → ℕ)
    (hk : 100 ≤ k) (hn : 0 < n) (hs : s ≤ n) (hm : X.card ≤ n)
    (hN : 4*k^17 ≤ N)
    (hq : k^18 * Nat.dist (s*X.card) (n*a) ≤ s*n)
    (hg : ∀ x ∈ X, Nat.dist (n*g x) (s*N) ≤ 2*n) :
    k^17 * Nat.dist (∑ x ∈ X, g x) (N*a) ≤ n*N := by
  have h₁ (x) (hx : x ∈ X) : n*g x ≤ s*N + 2*n :=
    (Nat.dist_tri_right' _ _).trans (Nat.add_le_add_left (hg x hx) _)
  have h₂ (x) (hx : x ∈ X) : s*N ≤ n*g x + 2*n :=
    (Nat.dist_tri_right _ _).trans (Nat.add_le_add_left (hg x hx) _)
  have hp := sum_le_sum h₁
  have hr := sum_le_sum h₂
  rw [←mul_sum,sum_const,smul_eq_mul,mul_add] at hp
  rw [sum_const,smul_eq_mul,sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hr
  have hd : Nat.dist (n * ∑ x ∈ X, g x) (X.card * (s*N)) ≤ X.card * (2*n) := by
    unfold Nat.dist
    omega
  have hb : 2 * (k^17 * Nat.dist (n * ∑ x ∈ X, g x) (X.card * (s*N))) ≤ n*(n*N) := by
    calc
      _ ≤ 2 * (k^17 * (n * (2*n))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (hd.trans (Nat.mul_le_mul_right _ hm)))
      _ = n*(n*(4*k^17)) := by ring
      _ ≤ n*(n*N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hN)
  have hq' : 2*k^17 * Nat.dist (s*X.card) (n*a) ≤ n*n := by
    have hk' : 2*k^17 ≤ k^18 := (Nat.mul_le_mul_right _ (show 2 ≤ k by omega)).trans_eq
      (by ring)
    exact ((Nat.mul_le_mul_right _ hk').trans hq).trans (Nat.mul_le_mul_right _ hs)
  have hc : 2 * (k^17 * Nat.dist (X.card * (s*N)) (n*(N*a))) ≤ n*(n*N) := by
    rw [show X.card * (s*N) = s*X.card*N from by ring,
      show n*(N*a) = n*a*N from by ring,Nat.dist_mul_right]
    have hh := Nat.mul_le_mul_right N hq'
    linarith only [hh]
  have ht := Nat.mul_le_mul_left (2*k^17) (Nat.dist.triangle_inequality
    (n * ∑ x ∈ X, g x) (X.card * (s*N)) (n*(N*a)))
  rw [Nat.dist_mul_left] at ht
  apply Nat.le_of_mul_le_mul_left _ hn
  linarith only [ht,hb,hc]

end Rota.Dense
