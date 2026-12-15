import Arithmetic.Bases.Exchanges.RotaTreeFourCost

/-!
# A compatible four-child draw

After rejection we reserve three columns. We bound expected cost squared
by 32 times the sum of the individual squared costs. For invalid plans
the same bound holds without squaring, with the three direct costs zero.
-/
noncomputable section
open scoped Classical
namespace Rota.Girth.Four
open Finset Tree
variable {ι : Type*} [Fintype ι] {D : Forest ι} {n : ℕ}
    {Flag : ι → Option ι → Prop} {L : ι → Option ι → Set (ι × ι)} {R : Routes ι}

def Valid (Flag : ι → Option ι → Prop) (L : ι → Option ι → Set (ι × ι)) (R : Routes ι)
    (j : ι) (k : Option ι) (r t : ι) (E : Set ι) : Prop :=
  Plan Flag L R j k r t E ∧ j ∉ E

def error (Flag : ι → Option ι → Prop) (L : ι → Option ι → Set (ι × ι)) (R : Routes ι)
    (j : ι) (k : Option ι) (r t : ι) (μ : Law (Set ι)) : ℝ :=
  μ.prob (fun E ↦ ¬ Valid Flag L R j k r t E)

lemma error_nonneg (Flag : ι → Option ι → Prop) (L : ι → Option ι → Set (ι × ι))
    (R : Routes ι) (j : ι) (k : Option ι) (r t : ι) (μ : Law (Set ι)) :
    0 ≤ error Flag L R j k r t μ := μ.const_le_avg fun _ ↦ bit_nonneg _

def combine (l m p : ι) (z : Quad ι) : Set ι :=
  insert l (insert m (insert p (z.1.1 ∪ z.1.2 ∪ z.2.1 ∪ z.2.2)))

def joined (h : Small D) (j r t i l m p s : ι) : Law (Set ι) :=
  draw (independent
      (independent (D j (some i) r t) (D l (some i) i s))
      (independent (D m (some i) i i) (D p (some s) s s)))
    (compatible {j,l,m,p})
    (accept (h.thin ..) (h.thin ..) (h.thin ..) (h.thin ..) j l m p) (combine l m p)

lemma combine_cost (l m p : ι) (z : Quad ι) {w : ι → ℝ} (hw : ∀ q, 0 ≤ w q) :
    expense w (combine l m p z) ≤ w l + (w m + (w p + 0)) +
      (expense w z.1.1 + expense w z.1.2 + (expense w z.2.1 + expense w z.2.2)) := by
  let A := z.1.1 ∪ z.1.2 ∪ z.2.1 ∪ z.2.2
  have he (q : ι) (U : Set ι) : expense w (insert q U) ≤ w q + expense w U := by
    have h0 : expense w (∅ : Set ι) = 0 := by simp [expense]
    simpa only [Set.union_empty,h0,add_zero] using expense_insert q U ∅ hw
  have hu (U V : Set ι) : expense w (U ∪ V) ≤ expense w U + expense w V := by
    unfold expense
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro q _
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (bit_or_le _ _) (hw _)
  change expense w (insert l (insert m (insert p A))) ≤ _
  have ha : expense w A ≤ expense w (z.1.1 ∪ z.1.2 ∪ z.2.1) + expense w z.2.2 := hu _ _
  linarith only [he l (insert m (insert p A)), he m (insert p A), he p A, ha,
    hu (z.1.1 ∪ z.1.2) z.2.1, hu z.1.1 z.1.2]

lemma joined_cost (h : Small D) (j r t i l m p s : ι) {w : ι → ℝ} (hw : ∀ q, 0 ≤ w q) :
    cost (joined h j r t i l m p s) w ≤ 2 * (w l + (w m + (w p + 0)) +
      (cost (D j (some i) r t) w + cost (D l (some i) i s) w +
        (cost (D m (some i) i i) w + cost (D p (some s) s s) w))) := by
  unfold cost joined
  let f (z : Quad ι) := w l + (w m + (w p + 0)) +
    (expense w z.1.1 + expense w z.1.2 + (expense w z.2.1 + expense w z.2.2))
  have hn (z : Quad ι) : 0 ≤ f z := (expense_nonneg hw _).trans (combine_cost l m p z hw)
  apply (draw_le _ _ _ _ f hn fun z _ ↦ combine_cost l m p z hw).trans
  simp only [independent_avg, f, Law.avg_add, Law.avg_const, le_refl]

private lemma sq_step (x y : ℝ) : (x+y)^2 ≤ 2 * (x^2+y^2) := by
  nlinarith only [sq_nonneg (x-y)]

private lemma sq_four (x y u v : ℝ) : (x+y+(u+v))^2 ≤ 4 * (x^2+y^2+(u^2+v^2)) := by
  linarith only [sq_step x y, sq_step u v, sq_step (x+y) (u+v)]

private lemma sq_seven (x y z a b c d : ℝ) :
    (2 * (x + (y + (z + 0)) + (a+b+(c+d))))^2 ≤
      32 * (x^2+y^2+z^2+a^2+b^2+c^2+d^2) := by
  rw [add_zero, ← add_assoc x y]
  have h := sq_four x y z 0
  simp only [add_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at h
  linarith only [h, sq_four a b c d, sq_step (x+y+z) (a+b+(c+d))]

lemma joined_square (h : Small D) (j r t i l m p s : ι) {w : ι → ℝ} (hw : ∀ q, 0 ≤ w q) :
    cost (joined h j r t i l m p s) w ^ 2 ≤ 32 * (w l ^ 2 + w m ^ 2 + w p ^ 2 +
      cost (D j (some i) r t) w ^ 2 + cost (D l (some i) i s) w ^ 2 +
      cost (D m (some i) i i) w ^ 2 + cost (D p (some s) s s) w ^ 2) :=
  (pow_le_pow_left₀ (cost_nonneg _ hw)
    (joined_cost h j r t i l m p s hw) 2).trans (sq_seven ..)

omit [Fintype ι] in
lemma joined_valid (F : Fan n Flag L R) {j r t i l m p : ι} {k : Option ι}
    (hk : Flag j k) (hz : (i,l) ∈ L j k) (hr : i ≠ r) (ht : i ≠ t)
    (hm : m ∈ R.more j i l) (hp : p ∈ R.last j i l m) {z : Quad ι}
    (hu : compatible {j,l,m,p} z)
    (ha : Valid Flag L R j (some i) r t z.1.1)
    (hb : Valid Flag L R l (some i) i (R.aux j i l m) z.1.2)
    (hc : Valid Flag L R m (some i) i i z.2.1)
    (hd : Valid Flag L R p (some (R.aux j i l m)) (R.aux j i l m) (R.aux j i l m) z.2.2) :
    Valid Flag L R j k r t (combine l m p z) := by
  have hv : Disjoint ({j,l,m,p} : Set ι) (z.1.1 ∪ z.1.2 ∪ z.2.1 ∪ z.2.2) :=
    Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
      ⟨Set.disjoint_union_right.mpr ⟨hu.1.1,hu.1.2.1⟩,hu.2.1.1⟩,hu.2.1.2.1⟩
  obtain ⟨hu1,hu2⟩ := Set.disjoint_union_left.mp hu.2.2
  obtain ⟨hac,had⟩ := Set.disjoint_union_right.mp hu1
  obtain ⟨hbc,hbd⟩ := Set.disjoint_union_right.mp hu2
  refine ⟨Plan.branch hk hz hr ht hm hp ha.1 hb.1 hc.1 hd.1 hv
    hu.1.2.2 hac had hbc hbd hu.2.1.2.2,?_⟩
  rintro (he | he | he | he)
  · exact F.other j k hk i l hz he.symm
  · exact (F.third j k hk i l hz m hm).1 he.symm
  · exact (F.fourth j k hk i l hz m hm p hp).1 he.symm
  · exact Set.disjoint_left.mp hv (by simp) he

lemma joined_error (F : Fan n Flag L R) (h : Small D) {j r t i l m p : ι} {k : Option ι}
    (hk : Flag j k) (hz : (i,l) ∈ L j k) (hr : i ≠ r) (ht : i ≠ t)
    (hm : m ∈ R.more j i l) (hp : p ∈ R.last j i l m) :
    error Flag L R j k r t (joined h j r t i l m p (R.aux j i l m)) ≤ 2 *
      (error Flag L R j (some i) r t (D j (some i) r t) +
       error Flag L R l (some i) i (R.aux j i l m) (D l (some i) i (R.aux j i l m)) +
       error Flag L R m (some i) i i (D m (some i) i i) +
       error Flag L R p (some (R.aux j i l m)) (R.aux j i l m) (R.aux j i l m)
         (D p (some (R.aux j i l m)) (R.aux j i l m) (R.aux j i l m))) := by
  let s := R.aux j i l m
  let A (u : Set ι) := ¬ Valid Flag L R j (some i) r t u
  let B (u : Set ι) := ¬ Valid Flag L R l (some i) i s u
  let C (u : Set ι) := ¬ Valid Flag L R m (some i) i i u
  let E (u : Set ι) := ¬ Valid Flag L R p (some s) s s u
  let f (z : Quad ι) := bit (A z.1.1) + bit (B z.1.2) + bit (C z.2.1) + bit (E z.2.2)
  have hn (z : Quad ι) : 0 ≤ f z :=
    add_nonneg (add_nonneg (add_nonneg (bit_nonneg _) (bit_nonneg _)) (bit_nonneg _))
      (bit_nonneg _)
  have hf (z : Quad ι) (hu : compatible {j,l,m,p} z) :
      bit (¬ Valid Flag L R j k r t (combine l m p z)) ≤ f z := by
    refine le_trans ?_ (add_le_add (add_le_add (bit_or_le _ _) le_rfl) le_rfl)
    refine le_trans ?_ (add_le_add (bit_or_le _ _) le_rfl)
    refine (bit_mono ?_).trans (bit_or_le _ _)
    intro he
    by_contra! hnone
    exact he (joined_valid F hk hz hr ht hm hp hu (not_not.mp hnone.1.1.1)
      (not_not.mp hnone.1.1.2) (not_not.mp hnone.1.2) (not_not.mp hnone.2))
  unfold error joined Law.prob
  refine (draw_le _ _ (combine l m p) (fun Z ↦ bit (¬ Valid Flag L R j k r t Z))
    f hn hf).trans_eq ?_
  simp only [f,independent_avg,Law.avg_add,Law.avg_const]
  rfl

end Rota.Girth.Four
