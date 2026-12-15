import Arithmetic.Bases.Types.RotaSageWeights
import Arithmetic.Bases.Types.RotaSageSlack

/-!
# Exact rounded mixtures

The real weights are rounded once over the family to get the slot counts,
and independently over the occurrences of each point for its usages.
The large-rank assumption keeps the rounding error below the prescribed
capacity, quota and transfer margins.
-/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Dense
open Binary Repeat

variable {α κ : Type*} [DecidableEq α] [Fintype κ] [DecidableEq κ]
    {R : Rank α} {c : α → κ} {a : κ → ℕ} {n k s h : ℕ}

omit [Fintype κ] in
private lemma Weighted.rounded (W : Weighted R c a n k s h)
    (hk : 100 ≤ k) (hh : 0 < h) (hn : k^20*h ≤ n) (hs : 0 < s)
    (hsn : s ≤ n) (hl : n ≤ k*s) (hd : n ≤ k*(n-s)) (ha : ∀ u, n ≤ k*a u) :
    Nonempty (Mix R c a n k s h) := by
  have hk' : 0 < k := by omega
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hs' : (s : ℝ) ≠ 0 := by positivity
  let r (i) := (n : ℝ) * W.w i / s
  have hr (i) (_ : i ∈ univ) : 0 ≤ r i := by
    have := W.nonneg i
    unfold r
    positivity
  have hsum : ∑ i, r i = (n : ℝ) := by
    simp only [r,div_eq_mul_inv,←sum_mul,←mul_sum,W.mass]
    rw [mul_assoc,mul_inv_cancel₀ hs',mul_one]
  obtain ⟨N,hN,hN'⟩ := round_sum univ r hr hsum
  let I (x) := univ.filter (fun i ↦ x ∈ W.M i)
  have htot (x) : ∑ i ∈ I x, W.w i = (a (c x) : ℝ) := by
    rw [show I x = univ.filter (fun i ↦ x ∈ W.M i) from rfl,sum_filter]
    exact W.exact_w x
  choose f hfreq hclose using fun x ↦ round_sum (I x) W.w (fun i _ ↦ W.nonneg i) (htot x)
  have hc (i) (x) (hx : x ∈ W.M i) : |(f x i : ℝ) - W.w i| ≤ 1 :=
    hclose x i (mem_filter.mpr ⟨mem_univ _,hx⟩)
  have hf (i) (x) (hx : x ∈ W.M i) : Nat.dist (n * f x i) (s * N i) ≤ 2*n :=
    both_close hs hsn (hc i x hx) (hN' i (mem_univ _))
  have hm (i) : n ≤ 3*k*h*N i :=
    many_of_close hs ((Nat.mul_le_mul_right h (scale_large hk)).trans hn)
      (W.lower i) (hN' i (mem_univ _))
  have hmt (i) := many_large hk hh hn (hm i)
  have hside (i) (x) (hx : x ∈ W.M i) :=
    sides_bound hk hn' hsn hl hd (hmt i) (hf i x hx)
  refine ⟨⟨W.M,W.w,N,fun i x ↦ f x i,W.base,W.mass,W.exact_w,?_,hc,hN,hm,
    fun i x hx ↦ (hside i x hx).1,fun i x hx ↦ (hside i x hx).2,?_,?_⟩⟩
  · intro x
    rw [←sum_filter]
    exact hfreq x
  · intro i u
    exact ample_bound hk hs hsn hd (ha u) (W.quota i u)
  · intro i u
    apply near_bound _ _ hk hn' hsn _ (hmt i) (W.quota i u)
    · exact fun x hx ↦ hf i x (mem_filter.mp hx).1
    · exact (card_le_card (filter_subset _ _)).trans_eq (W.base i).size

theorem mix (α κ : Type*) [DecidableEq α] [Fintype α] [Fintype κ] [DecidableEq κ] :
    MixAssertion α κ := by
  intro R c a n k s hk ht ht' hn ha hsn hd hdense hr hb
  have hk' : 0 < k := by omega
  have hlarge := large_bound hk (by positivity) hn
  have hnk : k^20 ≤ n :=
    (Nat.le_mul_of_pos_right _ (by positivity)).trans hlarge
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hnk
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp ht
  have hl : n ≤ k*s := (hdense u).trans (Nat.mul_le_mul_left _
    ((single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) (mem_univ u)).trans_eq ha))
  have hs : 0 < s := by
    by_contra! hh
    rw [show s = 0 by omega,mul_zero] at hl
    omega
  have hS (v) : 2*s ≤ k^20*a v := by
    calc
      _ ≤ 2*(k*a v) := Nat.mul_le_mul_left _ (hsn.trans (hdense v))
      _ = 2*k*a v := (mul_assoc _ _ _).symm
      _ ≤ k^20*a v := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right k (show 2 ≤ 6 by decide)).trans
        (scale_large hk))
  obtain ⟨h,hh,hbound,⟨W⟩⟩ := weighted R c a n k s hk ht ht' hnk hs ha hS hr hb
  exact ⟨h,hh,hbound,W.rounded hk hh ((Nat.mul_le_mul_left _ hbound).trans hlarge)
    hs hsn hl hd hdense⟩

end Rota.Dense
