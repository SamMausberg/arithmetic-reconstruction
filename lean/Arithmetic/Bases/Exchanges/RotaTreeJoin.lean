import Arithmetic.Bases.Exchanges.RotaTreeCost

/-! # Combining two child laws -/
noncomputable section
open scoped Classical
namespace Rota.Girth.Tree
open Finset

variable {ι : Type*} [Fintype ι] {D : Forest ι}

def Valid (Flag : ι → Option ι → Prop) (L : ι → Option ι → Set (ι × ι))
    (j : ι) (k : Option ι) (E : Set ι) : Prop :=
  Plan Flag L j k E ∧ j ∉ E

def error (Flag : ι → Option ι → Prop) (L : ι → Option ι → Set (ι × ι))
    (j : ι) (k : Option ι) (μ : Law (Set ι)) : ℝ :=
  μ.prob (fun E ↦ ¬ Valid Flag L j k E)

lemma error_nonneg (Flag : ι → Option ι → Prop) (L : ι → Option ι → Set (ι × ι))
    (j : ι) (k : Option ι) (μ : Law (Set ι)) : 0 ≤ error Flag L j k μ :=
  μ.const_le_avg fun _ ↦ bit_nonneg _

def combine (l : ι) (z : Set ι × Set ι) : Set ι := insert l (z.1 ∪ z.2)

def join (h : Small D) (j : ι) (z : ι × ι) : Law (Set ι) :=
  draw (independent (D j (some z.1)) (D z.2 (some z.1)))
    (Compatible j z.2) (h.accept j z.2 _) (combine z.2)

lemma join_cost (h : Small D) (j : ι) (z : ι × ι) {w : ι → ℝ} (hw : ∀ q, 0 ≤ w q) :
    cost (join h j z) w ≤
      2 * (w z.2 + cost (D j (some z.1)) w + cost (D z.2 (some z.1)) w) := by
  unfold cost join
  let f (u : Set ι × Set ι) := w z.2 + expense w u.1 + expense w u.2
  have hn (u : Set ι × Set ι) : 0 ≤ f u :=
    add_nonneg (add_nonneg (hw _) (expense_nonneg hw _)) (expense_nonneg hw _)
  apply (draw_le _ _ _ _ f hn fun u _ ↦ expense_insert z.2 u.1 u.2 hw).trans
  simp only [independent_avg, f, Law.avg_add, Law.avg_const, le_refl]

lemma join_square (h : Small D) (j : ι) (z : ι × ι) {w : ι → ℝ} (hw : ∀ q, 0 ≤ w q) :
    cost (join h j z) w ^ 2 ≤
      12 * (w z.2 ^ 2 + cost (D j (some z.1)) w ^ 2 + cost (D z.2 (some z.1)) w ^ 2) := by
  have he (x y z : ℝ) : (2 * (x+y+z))^2 ≤ 12 * (x^2+y^2+z^2) := by
    nlinarith only [sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg (x-z)]
  exact (pow_le_pow_left₀ (cost_nonneg _ hw) (join_cost h j z hw) 2).trans (he _ _ _)

variable {n : ℕ} {Flag : ι → Option ι → Prop} {L : ι → Option ι → Set (ι × ι)}

omit [Fintype ι] in
lemma joined_valid (F : Fan n Flag L) {j : ι} {k : Option ι} (hk : Flag j k)
    {z : ι × ι} (hz : z ∈ L j k) {u : Set ι × Set ι} (hu : Compatible j z.2 u)
    (ha : Valid Flag L j (some z.1) u.1) (hb : Valid Flag L z.2 (some z.1) u.2) :
    Valid Flag L j k (combine z.2 u) := by
  refine ⟨Plan.branch hk hz ha.1 hb.1 hu.1 ha.2 hb.2 hu.2.1 hu.2.2,?_⟩
  rintro (he | (he | he))
  · exact F.other j k hk _ _ hz he.symm
  · exact ha.2 he
  · exact hu.2.1 he

lemma join_error (F : Fan n Flag L) (h : Small D) {j : ι} {k : Option ι} (hk : Flag j k)
    {z : ι × ι} (hz : z ∈ L j k) :
    error Flag L j k (join h j z) ≤ 2 *
      (error Flag L j (some z.1) (D j (some z.1)) +
       error Flag L z.2 (some z.1) (D z.2 (some z.1))) := by
  let A (u : Set ι) := ¬ Valid Flag L j (some z.1) u
  let B (u : Set ι) := ¬ Valid Flag L z.2 (some z.1) u
  let f (u : Set ι × Set ι) := bit (A u.1) + bit (B u.2)
  have hn (u : Set ι × Set ι) : 0 ≤ f u := add_nonneg (bit_nonneg _) (bit_nonneg _)
  have hf (u : Set ι × Set ι) (hu : Compatible j z.2 u) :
      bit (¬ Valid Flag L j k (combine z.2 u)) ≤ f u := by
    refine (bit_mono ?_).trans (bit_or_le (A u.1) (B u.2))
    intro he
    by_cases ha : Valid Flag L j (some z.1) u.1
    · exact Or.inr fun hb ↦ he (joined_valid F hk hz hu ha hb)
    exact Or.inl ha
  unfold error join Law.prob
  refine (draw_le _ _ (combine z.2) (fun E ↦ bit (¬ Valid Flag L j k E)) f hn hf).trans_eq ?_
  rw [show f = fun u ↦ bit (A u.1) + bit (B u.2) from rfl, Law.avg_add]
  simp only [independent_avg, Law.avg_const]
  rfl

end Rota.Girth.Tree
