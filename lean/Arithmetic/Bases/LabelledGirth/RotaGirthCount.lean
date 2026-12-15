import Arithmetic.Bases.LabelledGirth.RotaGirthCountCode

/-!
# A bound on the number of candidate hyperplanes

We sum powers of label degrees rather than enumerating tuples. A new member of
a tuple either strictly decreases the rank of the running intersection or is one
of the few hyperplanes coded at that intersection. After enough strict decreases,
the girth assumption bounds the number of remaining labels.
-/
open Finset
open scoped Classical

noncomputable section
namespace Rota.Girth

namespace Count

variable {α : Type*} [Fintype α]
variable {M : Matroid α} {F G Z Q : Set α} {n d p s₀ s : ℕ}

private theorem low_rank_card (hg : HighGirth M n d) (h : rk M G < n - d) :
    G.ncard ≤ n := by
  by_contra! hlarge
  obtain ⟨I, hIG, hI⟩ := Set.exists_subset_card_eq
    (show n - d ≤ G.ncard by omega)
  have hle := rk_mono M hIG
  rw [rk_of_indep (hg I hI.le), hI] at hle
  omega

omit [Fintype α] in
private theorem sum_with_exceptions (L : Finset (Set α)) (G : Set α) (f : Set α → ℕ)
    (A B c : ℕ) (he : (L.filter (G ⊆ ·)).card ≤ c)
    (ha : ∀ H ∈ L, ¬ G ⊆ H → f H ≤ A) (hb : ∀ H ∈ L, f H ≤ B) :
    ∑ H ∈ L, f H ≤ L.card * A + c * B := by
  calc
    _ ≤ ∑ H ∈ L, (A + if G ⊆ H then B else 0) := by
      refine sum_le_sum fun H hH ↦ ?_
      split
      · exact (hb H hH).trans (Nat.le_add_left B A)
      · rename_i hn
        exact (ha H hH hn).trans (Nat.le_add_right A _)
    _ = L.card * A + (L.filter (G ⊆ ·)).card * B := by
      rw [sum_add_distrib, ← sum_filter]
      simp
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right B he) _

/-- The leading factor `L.card` avoids the negative exponent that would otherwise
occur at moment zero. -/
theorem moment_upper (hN : Fintype.card α = n ^ 2) (hM : M.E = Set.univ)
    (hrM : rk M Set.univ = n) (hg : HighGirth M n d) (hF : Closed M F)
    (hsp : Spread M F Z n d p) (hp : 0 < p)
    (L : Finset (Set α)) (hc : ∀ H ∈ L, H ∈ Candidates M F Z Q s₀ s)
    (r : ℕ) (G : Set α) (hGF : G ⊆ F) (hG : Closed M G)
    (hr : rk M G < n - d + r) :
    L.card * moment L (Q ∩ G) r ≤
      (n * L.card + r * n ^ 2 * codeSize n p s) * L.card ^ r := by
  induction r generalizing G with
  | zero =>
    have hq : (Q ∩ G).ncard ≤ n :=
      (Set.ncard_le_ncard Set.inter_subset_right).trans (low_rank_card hg hr)
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left L.card
      ((moment_le L (Q ∩ G) 0).trans (Nat.mul_le_mul_right _ hq))
  | succ r ih =>
    by_cases hlow : rk M G < n - d
    · have hq : (Q ∩ G).ncard ≤ n :=
        (Set.ncard_le_ncard Set.inter_subset_right).trans (low_rank_card hg hlow)
      calc
        _ ≤ L.card * (n * L.card ^ (r + 1)) :=
          Nat.mul_le_mul_left _ ((moment_le L (Q ∩ G) _).trans (Nat.mul_le_mul_right _ hq))
        _ = n * L.card * L.card ^ (r + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    have he : (L.filter (G ⊆ ·)).card ≤ codeSize n p s := by
      apply code_bound (Q := Q) (s₀ := s₀) hN hM hrM hF hsp hp hGF hG (le_of_not_gt hlow)
      intro H hH
      exact ⟨(mem_filter.mp hH).2, hc H (mem_filter.mp hH).1⟩
    let A := (n * L.card + r * n ^ 2 * codeSize n p s) * L.card ^ r
    let B := L.card * (n ^ 2 * L.card ^ r)
    rw [moment_succ, mul_sum]
    calc
      _ ≤ L.card * A + codeSize n p s * B := by
        apply sum_with_exceptions L G _ A B _ he
        · intro H hH hn
          have hGH := closed_inter hM hG (hc H hH).2.1
          have hlt := rk_strict_of_closed hM hGH
            (show G ∩ H ⊂ G from ⟨Set.inter_subset_left, fun h ↦ hn (h.trans Set.inter_subset_right)⟩)
          rw [Set.inter_assoc]
          exact ih (G ∩ H) (Set.inter_subset_left.trans hGF) hGH (by omega)
        · intro H _
          have hN' : ((Q ∩ G) ∩ H).ncard ≤ n ^ 2 := by
            simpa [Nat.card_eq_fintype_card, hN] using Set.ncard_le_card ((Q ∩ G) ∩ H)
          exact Nat.mul_le_mul_left _ ((moment_le L _ _).trans (Nat.mul_le_mul_right _ hN'))
      _ = _ := by unfold A B; rw [pow_succ]; ring

private theorem combine_bounds {m r n c : ℕ} (hn : 0 < n)
    (h : m * (2 * n * m ^ r) ≤ (n * m + c) * m ^ r) : m ≤ c := by
  by_cases hm : m = 0
  · omega
  have hp := pow_pos (Nat.pos_of_ne_zero hm) r
  rw [← mul_assoc] at h
  have hh := Nat.le_of_mul_le_mul_right h hp
  rw [show m * (2 * n) = n * m + n * m by ring] at hh
  exact (Nat.le_mul_of_pos_left m hn).trans (Nat.le_of_add_le_add_left hh)

theorem count (hN : Fintype.card α = n ^ 2) (hM : M.E = Set.univ)
    (hrM : rk M Set.univ = n) (hg : HighGirth M n d) (hF : Closed M F)
    (hsp : Spread M F Z n d p) (hp : 0 < p)
    (hn : 0 < n) (hd : d ≤ n)
    (hQ : Q ⊆ F) {q : ℝ} (hs : (s₀ : ℝ) < q) (hq : q ≤ (Q.ncard : ℝ))
    (hj : 2 * (n : ℝ) ≤ q * (1 - s₀ / q) ^ (d + 1))
    (L : Finset (Set α)) (hc : ∀ H ∈ L, H ∈ Candidates M F Z Q s₀ s) :
    L.card ≤ familySize n d p s := by
  have hu := moment_upper hN hM hrM hg hF hsp hp L hc (d + 1) F
    Set.Subset.rfl hF (by have := rk_mono M (Set.subset_univ F); omega)
  rw [Set.inter_eq_self_of_subset_left hQ] at hu
  have hl := moment_lower L Q hs hq hj (fun H hH ↦ (hc H hH).2.2.2.1)
  exact combine_bounds hn ((Nat.mul_le_mul_left L.card hl).trans hu)

end Count

/-- The finite hyperplane counting input to the high-girth argument. -/
theorem countAssertion (α : Type*) [Fintype α] : CountAssertion α := by
  intro n d a b p s₀ t M F Z Q s hpar hN hM hrM hg hF _ hsp hQ hq
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 3) hpar.n_ge
  have hd : d ≤ n := (Nat.le_mul_of_pos_left d
    (Nat.mul_pos (by decide : 0 < 100) (lt_of_lt_of_le (by decide : 0 < 1000) hpar.a_ge))).trans
      hpar.big
  rw [Set.ncard_eq_toFinset_card']
  exact Count.count hN hM hrM hg hF hsp hpar.p_pos hn hd
    (hQ.trans Set.diff_subset) hpar.room hq hpar.jensen _ (fun _ h ↦ Set.mem_toFinset.mp h)

end Rota.Girth
