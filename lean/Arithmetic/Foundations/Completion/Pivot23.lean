import Mathlib.Tactic

/-!
# Sampling nonsingular pivots

The first theorem counts reversible exchanges in any family of sets
of fixed size. In the application one side of a pivot is held fixed.
The remaining bounds give the averaging argument on the two sides
and the estimate for zero entries of a matrix of small relative deficit.
-/
namespace Pivot23
open Finset

private lemma parts_count {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [card_filter, card_filter, ← sum_add_distrib]
  calc
    _ = ∑ _x ∈ s, 1 := by
      apply sum_congr rfl
      intro x _
      by_cases h : p x <;> simp [h]
    _ = _ := by simp

section Exchange
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exchanges into a missing index that leave the family. -/
def forbidden (Ω : Finset (Finset ι)) (i : ι) (s : Finset ι) :=
  (s.filter (fun j => insert i (s.erase j) ∉ Ω)).card

/-- The set of indices counted as present may be enlarged in a
way depending on the selected set. -/
theorem exchange (Ω : Finset (Finset ι)) (b : ℕ)
    (size : ∀ s ∈ Ω, s.card = b)
    (A : Finset ι → Finset ι) (larger : ∀ s ∈ Ω, s ⊆ A s) (i : ι) :
    b * Ω.card ≤ Fintype.card ι * (Ω.filter (fun s => i ∈ A s)).card +
      ∑ s ∈ Ω with i ∉ A s, forbidden Ω i s := by
  let no := Ω.filter (fun s => i ∉ A s)
  let yes := Ω.filter (fun s => i ∈ A s)
  let good (s : Finset ι) := s.filter fun j => insert i (s.erase j) ∈ Ω
  let fromSet : Finset ((_ : Finset ι) × ι) := no.sigma good
  let toSet : Finset ((_ : Finset ι) × ι) := yes.sigma fun s => univ \ s
  let move : ((_ : Finset ι) × ι) → ((_ : Finset ι) × ι) :=
    fun p => ⟨insert i (p.1.erase p.2), p.2⟩
  let back : ((_ : Finset ι) × ι) → ((_ : Finset ι) × ι) :=
    fun p => ⟨insert p.2 (p.1.erase i), p.2⟩
  have missing : ∀ s ∈ no, i ∉ s := by
    intro s hs hi
    obtain ⟨hs', h⟩ := mem_filter.mp hs
    exact h (larger _ hs' hi)
  have restores : ∀ p ∈ fromSet, back (move p) = p := by
    rintro ⟨s,j⟩ hp
    obtain ⟨hs,hj⟩ := mem_sigma.mp hp
    have hx : i ∉ s.erase j := fun h => missing _ hs (mem_erase.mp h).2
    have hy : j ∈ s := (mem_filter.mp hj).1
    simp only [move, back, erase_insert hx, insert_erase hy]
  have bound : fromSet.card ≤ toSet.card := by
    apply card_le_card_of_injOn move
    · rintro ⟨s,j⟩ hp
      obtain ⟨hs,hj⟩ := mem_sigma.mp hp
      obtain ⟨hj',ht⟩ := mem_filter.mp hj
      apply mem_sigma.mpr
      refine ⟨mem_filter.mpr ⟨ht,larger _ ht (mem_insert_self ..)⟩, ?_⟩
      have ne : j ≠ i := fun h => missing _ hs (h ▸ hj')
      exact mem_sdiff.mpr ⟨mem_univ _, by simp [move, ne]⟩
    · intro p hp q hq e
      exact (restores p hp).symm.trans ((congrArg back e).trans (restores q hq))
  have total : fromSet.card + ∑ s ∈ no, forbidden Ω i s = no.card * b := by
    rw [show fromSet = no.sigma good from rfl, card_sigma, ← sum_add_distrib]
    calc
      _ = ∑ _s ∈ no, b := by
        apply sum_congr rfl
        intro s hs
        rw [← size s (mem_filter.mp hs).1]
        exact parts_count _ _
      _ = _ := by simp
  have targets : toSet.card + yes.card * b = yes.card * Fintype.card ι := by
    rw [show toSet = yes.sigma (fun s => univ \ s) from rfl, card_sigma]
    have eq : yes.card * b = ∑ _s ∈ yes, b := by simp
    rw [eq, ← sum_add_distrib]
    calc
      _ = ∑ _s ∈ yes, Fintype.card ι := by
        apply sum_congr rfl
        intro s hs
        rw [← size s (mem_filter.mp hs).1, card_sdiff_of_subset (subset_univ _), card_univ,
          Nat.sub_add_cancel (card_le_univ s)]
      _ = _ := by simp
  have parts : yes.card + no.card = Ω.card := parts_count _ _
  change b * Ω.card ≤ Fintype.card ι * yes.card + ∑ s ∈ no, forbidden Ω i s
  rw [← parts, mul_add, mul_comm b yes.card, mul_comm b no.card,
    mul_comm (Fintype.card ι)]
  omega

end Exchange

section Middle
variable {ι κ ω : Type*} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

private def marked (A : Finset ι) (D : Finset κ) (p : ι × κ) : ℚ :=
  if p.1 ∈ A ∨ p.2 ∈ D then 1 else 0

private def outside (A : Finset ι) (i : ι) (x : ℚ) : ℚ :=
  if i ∈ A then 0 else x

private def errorTerm (t : ℚ) (A : Finset ι) (F : ι → ℚ)
    (G : κ → ℚ) (p : ι × κ) : ℚ :=
  (1-t)*F p.1 + outside A p.1 (G p.2)

omit [DecidableEq κ] in
/-- Sum the errors over just the marked cells. A column error can only
be counted in a row that has not yet been selected. -/
private lemma budget (n t : ℚ) (ht : t ≤ 1) (M : Finset (ι × κ))
    (A : Finset ι) (F : ι → ℚ) (G : κ → ℚ)
    (hf : ∀ i, 0 ≤ F i) (hg : ∀ j, 0 ≤ G j)
    (width : (Fintype.card κ : ℚ) ≤ n)
    (rows : ((univ \ A).card : ℚ) ≤ (1-t)*n) :
    ∑ p ∈ M, errorTerm t A F G p ≤ (1-t)*n*((∑ i, F i) + ∑ j, G j) := by
  have ht' : 0 ≤ 1-t := by linarith
  have all : M ⊆ univ ×ˢ univ := by simp
  refine (sum_le_sum_of_subset_of_nonneg all ?_).trans ?_
  · rintro ⟨i,j⟩ _ _
    have p := mul_nonneg ht' (hf i)
    by_cases h : i ∈ A <;> simp [errorTerm, outside, h, p, add_nonneg p (hg j)]
  · simp only [errorTerm, sum_add_distrib]
    rw [mul_add]
    apply add_le_add
    · rw [sum_product]
      simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
      have h1 : 0 ≤ ∑ i, F i := sum_nonneg fun i _ => hf i
      nlinarith [mul_nonneg (sub_nonneg.mpr width) (mul_nonneg ht' h1)]
    · rw [sum_product_right]
      have line (j : κ) :
          ∑ i, outside A i (G j) = ((univ \ A).card : ℚ)*G j := by
        rw [← nsmul_eq_mul, ← sum_const]
        have e : univ \ A = univ.filter (fun i => i ∉ A) := by ext; simp
        rw [e, sum_filter]
        apply sum_congr rfl
        intro i _
        by_cases h : i ∈ A <;> simp [outside, h]
      simp_rw [line]
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_right rows (sum_nonneg fun j _ => hg j)

/-- The two exchange bounds, with the second conditional on the row
set, give the exact mean drop for the invertible middle factor. The
quantities F,G count forbidden exchanges only on the free coordinates.
All sums use counting measure. -/
theorem middle (Ω : Finset ω) (n t : ℚ) (hn : 0 < n) (ht : t ≤ 1)
    (M : Finset (ι × κ)) (A : ω → Finset ι) (D : ω → Finset κ)
    (F : ω → ι → ℚ) (G : ω → κ → ℚ) (loss : ω → ℚ)
    (hf : ∀ x i, 0 ≤ F x i) (hg : ∀ x j, 0 ≤ G x j)
    (width : (Fintype.card κ : ℚ) ≤ n)
    (rows : ∀ x ∈ Ω, ((univ \ A x).card : ℚ) ≤ (1-t)*n)
    (cost : ∀ x ∈ Ω, (∑ i, F x i) + (∑ j, G x j) ≤ loss x)
    (drop : ∀ x ∈ Ω,
      (∑ p ∈ M, if p.1 ∈ A x ∨ p.2 ∈ D x then (1:ℚ) else 0) ≤ loss x)
    (first : ∀ i, ∑ x ∈ Ω, (t*n - n*(if i ∈ A x then 1 else 0) - F x i) ≤ 0)
    (second : ∀ i j, ∑ x ∈ Ω, (if i ∈ A x then (0:ℚ)
      else t*n - n*(if j ∈ D x then 1 else 0) - G x j) ≤ 0) :
    t * M.card * Ω.card ≤ ∑ x ∈ Ω, loss x := by
  have ht' : 0 ≤ 1-t := by linarith
  have perMark (p : ι × κ) :
      ∑ x ∈ Ω, ((2*t-t^2)*n -
        (n*marked (A x) (D x) p + errorTerm t (A x) (F x) (G x) p)) ≤ 0 := by
    have h := add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht' (first p.1))
      (second p.1 p.2)
    rw [mul_sum, ← sum_add_distrib] at h
    refine le_trans (sum_le_sum ?_) h
    intro x _
    by_cases a : p.1 ∈ A x <;> by_cases d : p.2 ∈ D x <;>
      simp [marked, errorTerm, outside, a, d] <;> apply le_of_eq <;> ring
  have perPivot (x : ω) (hx : x ∈ Ω) :
      ∑ p ∈ M, (n*marked (A x) (D x) p +
        errorTerm t (A x) (F x) (G x) p) ≤ (2-t)*n*loss x := by
    rw [sum_add_distrib, ← mul_sum]
    have h := budget n t ht M (A x) (F x) (G x) (hf x) (hg x) width (rows x hx)
    have h' := h.trans (mul_le_mul_of_nonneg_left (cost x hx) (mul_nonneg ht' hn.le))
    exact (add_le_add (mul_le_mul_of_nonneg_left (drop x hx) hn.le) h').trans
      (le_of_eq (by ring))
  have a := sum_nonpos (s := M) (fun p _ => perMark p)
  rw [sum_comm] at a
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at a
  have b := sum_le_sum perPivot
  rw [← mul_sum] at b
  have positive : 0 < (2-t)*n := mul_pos (by linarith) hn
  apply le_of_mul_le_mul_left _ positive
  linarith

end Middle

/-- Combine the space and middle losses. The two inequalities use
counting averages in the same units as the two deficits. -/
theorem normalized {n b f d₀ d₁ l₀ l₁ : ℚ} (hn : 0 < n)
    (hf : 0 ≤ f) (hb : b < n+f)
    (space : n*l₀ ≥ b*d₀ - f*(l₀+l₁))
    (core : n*l₁ ≥ b*d₁) :
    (d₀+d₁-l₀-l₁)/(n-b+f) ≤ (d₀+d₁)/(n+f) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- If row i vanishes on z i columns spanning dimension a i in the
second factor, the two rank estimates give the following zero count. -/
theorem zeroCount {ι : Type*} [Fintype ι] {m d : ℚ} (z a : ι → ℚ)
    (hm : 0 < m) (md : m ≤ Fintype.card ι) (hd : 0 ≤ d)
    (za : ∀ i, a i ≤ z i) (hz : ∀ i, z i ≤ Fintype.card ι)
    (ha : ∀ i, 0 ≤ a i) (total : ∑ i, a i ≤ d)
    (bound : ∀ i, (m - a i)*(z i - a i) ≤ d) :
    m * (∑ i, z i) ≤ 4 * (Fintype.card ι : ℚ) * d := by
  let n : ℚ := Fintype.card ι
  have step (i : ι) : m*z i ≤ 2*n*a i + 2*d := by
    have hi : z i ≤ n := hz i
    have hnm : m ≤ n := md
    by_cases h : m ≤ 2*a i
    · nlinarith [mul_le_mul_of_nonneg_left hi hm.le,
        mul_le_mul_of_nonneg_right h (hm.le.trans hnm)]
    · nlinarith [bound i, mul_nonneg (sub_nonneg.mpr (za i))
          (sub_nonneg.mpr (le_of_not_ge h)), mul_le_mul_of_nonneg_right hnm (ha i),
          mul_nonneg (hm.le.trans hnm) (ha i)]
  have h := sum_le_sum (s := univ) (fun i _ => step i)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h
  unfold n at h
  nlinarith [mul_le_mul_of_nonneg_left total (hm.le.trans md)]

/-- In a trial extension the relative budget per remaining rank is
controlled by the original budget, even just before the last step. -/
theorem rankBudget {s n f : ℚ} (hs : 0 ≤ s) (hf : f < n)
    (hn : 0 < n) (small : s ≤ n^2) :
    (s-f^2)/(n-f) ≤ 2*s/n := by
  rw [div_le_div_iff₀ (sub_pos.mpr hf) hn]
  have q : 0 ≤ (n*f-s)^2 + s*(n^2-s) := by
    exact add_nonneg (sq_nonneg _) (mul_nonneg hs (sub_nonneg.mpr small))
  apply le_of_mul_le_mul_left _ hn
  linarith

end Pivot23
