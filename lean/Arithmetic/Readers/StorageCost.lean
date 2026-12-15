import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
A numerical lemma for four-way storage. At a vertex with outgoing costs x,y,z,
the first test is summed over the three neighbors. The second picks the
cheaper of the two remaining tests. The total over all vertices is at most
12 when opposite costs have sum at most 2.
-/

noncomputable section
namespace ExactStorage

def rowCost (x y z : ℝ) : ℝ :=
  x * min y z + y * min x z + z * min x y

lemma rowCost_mono {x y z X Y Z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hX : x ≤ X) (hY : y ≤ Y) (hZ : z ≤ Z) :
    rowCost x y z ≤ rowCost X Y Z := by
  exact add_le_add (add_le_add
    (mul_le_mul hX (min_le_min hY hZ) (le_min hy hz) (hx.trans hX))
    (mul_le_mul hY (min_le_min hX hZ) (le_min hx hz) (hy.trans hY)))
    (mul_le_mul hZ (min_le_min hX hY) (le_min hx hy) (hz.trans hZ))

lemma rowCost_zero {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) : rowCost 0 y z = 0 := by
  simp [rowCost, min_eq_left hy, min_eq_left hz]

lemma rowCost_two {x y : ℝ} (hx : x ≤ 1) (hy : -1 ≤ y) :
    rowCost 2 (1+x) (1+ -y) = 4 + 2*(x-y) + 2*min x (-y) - 2*x*y := by
  have a : 1+x ≤ 2 := by linarith
  have b : 1+ -y ≤ 2 := by linarith
  unfold rowCost
  rw [min_eq_right a, min_eq_right b, min_add_add_left]
  ring

/-- A cube inequality. Uniformly scaling all three variables proves the
stronger quadratic bound when their magnitudes are small. -/
lemma triple_bound {x y z r : ℝ}
    (hx : -r ≤ x ∧ x ≤ r) (hy : -r ≤ y ∧ y ≤ r) (hz : -r ≤ z ∧ z ≤ r) :
    -(r^2) ≤ x*y + y*z + z*x := by
  rcases hx with ⟨x₁,x₂⟩
  rcases hy with ⟨y₁,y₂⟩
  rcases hz with ⟨z₁,z₂⟩
  have hr : 0 ≤ r := by linarith
  rcases hr.eq_or_lt with h | h
  · have X : x = 0 := by linarith
    have Y : y = 0 := by linarith
    have Z : z = 0 := by linarith
    simp [X,Y,Z,← h]
  have p : 0 ≤ (r+x)*(r+y)*(r+z) := mul_nonneg
    (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have m : 0 ≤ (r-x)*(r-y)*(r-z) := mul_nonneg
    (mul_nonneg (by linarith) (by linarith)) (by linarith)
  apply le_of_mul_le_mul_left _ h
  linarith only [p, m]

lemma triangle_min {x y z : ℝ}
    (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1) (hz : -1 ≤ z ∧ z ≤ 1) :
    min x (-y) + min y (-z) + min z (-x) ≤ x*y + y*z + z*x := by
  let r := -(min x (-y) + min y (-z) + min z (-x))
  have a : -r ≤ x ∧ x ≤ r := by
    unfold r
    constructor
    · linarith only [min_le_left x (-y), min_le_right y (-z), min_le_left z (-x)]
    · linarith only [min_le_right x (-y), min_le_left y (-z), min_le_right z (-x)]
  have b : -r ≤ y ∧ y ≤ r := by
    unfold r
    constructor
    · linarith only [min_le_left x (-y), min_le_left y (-z), min_le_right z (-x)]
    · linarith only [min_le_right x (-y), min_le_right y (-z), min_le_left z (-x)]
  have c : -r ≤ z ∧ z ≤ r := by
    unfold r
    constructor
    · linarith only [min_le_right x (-y), min_le_left y (-z), min_le_left z (-x)]
    · linarith only [min_le_left x (-y), min_le_right y (-z), min_le_right z (-x)]
  rcases le_total r 1 with h | h
  · have h0 : 0 ≤ r := by linarith only [a.1, a.2]
    have p := triple_bound a b c
    have : r^2 ≤ r := by nlinarith
    unfold r at p this
    linarith only [p,this]
  · have p := triple_bound hx hy hz
    unfold r at h
    linarith only [p,h]

lemma triangle_cost {x y z : ℝ}
    (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1) (hz : -1 ≤ z ∧ z ≤ 1) :
    rowCost 2 (1+x) (1+ -y) + rowCost 2 (1+y) (1+ -z) +
      rowCost 2 (1+z) (1+ -x) ≤ 12 := by
  rw [rowCost_two hx.2 hy.1, rowCost_two hy.2 hz.1, rowCost_two hz.2 hx.1]
  linarith only [triangle_min hx hy hz]

/-- The coefficient of the linear term on a ray is nonpositive after
subtracting twice the sum of deviations. -/
lemma rowCost_radial {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) (x y z : ℝ) :
    rowCost (1+t*x) (1+t*y) (1+t*z) ≤
    3 + t^2 * (rowCost (1+x) (1+y) (1+z) - 3) + 2*t*(1-t)*(x+y+z) := by
  have p : 0 ≤ t*(1-t)*(x+y+z - (min x y + min x z + min y z)) := by
    apply mul_nonneg (mul_nonneg ht (sub_nonneg.mpr h1))
    linarith only [min_le_left x y, min_le_right x z, min_le_left y z]
  simp only [rowCost, min_add_add_left, ← mul_min_of_nonneg _ _ ht]
  linarith only [p]

/-- Antisymmetric coordinates on the six undirected edges of K₄.
The directed costs are 1 plus the corresponding signed coordinate. -/
def tetra (a b c d e f : ℝ) : ℝ :=
  rowCost (1+a) (1+b) (1+c) + rowCost (1+ -a) (1+d) (1+e) +
  rowCost (1+ -b) (1+ -d) (1+f) + rowCost (1+ -c) (1+ -e) (1+ -f)

lemma tetra_radial {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) (a b c d e f : ℝ) :
    tetra (t*a) (t*b) (t*c) (t*d) (t*e) (t*f) ≤
      12 + t^2 * (tetra a b c d e f - 12) := by
  simp only [tetra, ← mul_neg]
  linarith only [rowCost_radial ht h1 a b c, rowCost_radial ht h1 (-a) d e,
    rowCost_radial ht h1 (-b) (-d) f, rowCost_radial ht h1 (-c) (-e) (-f)]

/-- A zero edge wipes out its entire row. The remaining three rows increase
if their entries opposite that row are all set to two. -/
lemma tetra_first {a b c d e f : ℝ} (ha : a = -1)
    (hb : -1 ≤ b ∧ b ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1)
    (hd : -1 ≤ d ∧ d ≤ 1) (he : -1 ≤ e ∧ e ≤ 1) (hf : -1 ≤ f ∧ f ≤ 1) :
    tetra a b c d e f ≤ 12 := by
  have he' : -1 ≤ -e ∧ -e ≤ 1 := ⟨by linarith [he.2], by linarith [he.1]⟩
  have tri := triangle_cost hd he' hf
  have row2 : rowCost (1+ -b) (1+ -d) (1+f) ≤ rowCost 2 (1+ -d) (1+f) :=
    rowCost_mono (by linarith [hb.2]) (by linarith [hd.2]) (by linarith [hf.1])
      (by linarith [hb.1]) le_rfl le_rfl
  have row3 : rowCost (1+ -c) (1+ -e) (1+ -f) ≤ rowCost 2 (1+ -e) (1+ -f) :=
    rowCost_mono (by linarith [hc.2]) (by linarith [he.2]) (by linarith [hf.2])
      (by linarith [hc.1]) le_rfl le_rfl
  have swap : rowCost 2 (1+ -d) (1+f) = rowCost 2 (1+f) (1+ -d) := by
    simp only [rowCost, min_comm]
    ring
  rw [swap] at row2
  simp only [tetra, ha, neg_neg, add_neg_cancel, one_add_one_eq_two,
    rowCost_zero (show 0 ≤ 1+b by linarith [hb.1]) (show 0 ≤ 1+c by linarith [hc.1])] 
  rw [neg_neg] at tri
  linarith only [tri, row2, row3]

lemma tetra_first_abs {a b c d e f : ℝ} (ha : |a| = 1)
    (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1) (he : |e| ≤ 1) (hf : |f| ≤ 1) :
    tetra a b c d e f ≤ 12 := by
  rcases eq_or_eq_neg_of_abs_eq ha with h | h
  · have P : tetra a b c d e f = tetra (-a) d e b c f := by
      simp only [tetra, rowCost, neg_neg, min_comm]
      ring
    rw [P]
    exact tetra_first (by rw [h]) (abs_le.mp hd) (abs_le.mp he) (abs_le.mp hb)
      (abs_le.mp hc) (abs_le.mp hf)
  · exact tetra_first h (abs_le.mp hb) (abs_le.mp hc) (abs_le.mp hd)
      (abs_le.mp he) (abs_le.mp hf)

/-- Relabelling the vertices moves any chosen boundary edge into first place. -/
lemma tetra_boundary {a b c d e f : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hd : |d| ≤ 1) (he : |e| ≤ 1) (hf : |f| ≤ 1)
    (boundary : |a| = 1 ∨ |b| = 1 ∨ |c| = 1 ∨ |d| = 1 ∨ |e| = 1 ∨ |f| = 1) :
    tetra a b c d e f ≤ 12 := by
  rcases boundary with h | h | h | h | h | h
  · exact tetra_first_abs h hb hc hd he hf
  · have P : tetra a b c d e f = tetra b a c (-d) f e := by
      simp only [tetra, rowCost, neg_neg, min_comm]
      ring
    rw [P]
    exact tetra_first_abs h ha hc (by rw [abs_neg]; exact hd) hf he
  · have P : tetra a b c d e f = tetra c a b (-e) (-f) d := by
      simp only [tetra, rowCost, neg_neg, min_comm]
      ring
    rw [P]
    exact tetra_first_abs h ha hb (by rw [abs_neg]; exact he) (by rw [abs_neg]; exact hf) hd
  · have P : tetra a b c d e f = tetra d (-a) e (-b) f c := by
      simp only [tetra, rowCost, neg_neg, min_comm]
      ring
    rw [P]
    exact tetra_first_abs h (by rw [abs_neg]; exact ha) he (by rw [abs_neg]; exact hb) hf hc
  · have P : tetra a b c d e f = tetra e (-a) d (-c) (-f) b := by
      simp only [tetra, rowCost, neg_neg, min_comm]
      ring
    rw [P]
    exact tetra_first_abs h (by rw [abs_neg]; exact ha) hd (by rw [abs_neg]; exact hc) (by rw [abs_neg]; exact hf) hb
  · have P : tetra a b c d e f = tetra f (-b) (-d) (-c) (-e) a := by
      simp only [tetra, rowCost, neg_neg, min_comm]
      ring
    rw [P]
    exact tetra_first_abs h (by rw [abs_neg]; exact hb) (by rw [abs_neg]; exact hd) (by rw [abs_neg]; exact hc) (by rw [abs_neg]; exact he) ha

theorem tetra_bound {a b c d e f : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hd : |d| ≤ 1) (he : |e| ≤ 1) (hf : |f| ≤ 1) :
    tetra a b c d e f ≤ 12 := by
  let t := max |a| (max |b| (max |c| (max |d| (max |e| |f|))))
  have ht : t ≤ 1 := max_le ha (max_le hb (max_le hc (max_le hd (max_le he hf))))
  have all : |a| ≤ t ∧ |b| ≤ t ∧ |c| ≤ t ∧ |d| ≤ t ∧ |e| ≤ t ∧ |f| ≤ t := by
    simpa only [max_le_iff] using (show max |a| (max |b| (max |c| (max |d| (max |e| |f|)))) ≤ t from le_rfl)
  obtain ⟨A,B,C,D,E,F⟩ := all
  rcases lt_or_eq_of_le ((abs_nonneg a).trans A) with H | H
  · have scale (x : ℝ) (h : |x| ≤ t) : |x / t| ≤ 1 := by
      rw [abs_div, abs_of_pos H, div_le_iff₀ H, one_mul]
      exact h
    have boundary : |a/t| = 1 ∨ |b/t| = 1 ∨ |c/t| = 1 ∨
                    |d/t| = 1 ∨ |e/t| = 1 ∨ |f/t| = 1 := by
      have scale1 (x : ℝ) (h : t = |x|) : |x/t| = 1 := by
        rw [abs_div, abs_of_pos H, ← h, div_self H.ne']
      rcases max_choice |a| (max |b| (max |c| (max |d| (max |e| |f|)))) with h | h
      · exact Or.inl (scale1 a h)
      refine Or.inr ?_
      rcases max_choice |b| (max |c| (max |d| (max |e| |f|))) with i | i
      · exact Or.inl (scale1 b (h.trans i))
      refine Or.inr ?_
      rcases max_choice |c| (max |d| (max |e| |f|)) with j | j
      · exact Or.inl (scale1 c ((h.trans i).trans j))
      refine Or.inr ?_
      rcases max_choice |d| (max |e| |f|) with k | k
      · exact Or.inl (scale1 d (((h.trans i).trans j).trans k))
      refine Or.inr ?_
      rcases max_choice |e| |f| with l | l
      · exact Or.inl (scale1 e ((((h.trans i).trans j).trans k).trans l))
      · exact Or.inr (scale1 f ((((h.trans i).trans j).trans k).trans l))
    have p := tetra_boundary (scale _ A) (scale _ B) (scale _ C) (scale _ D)
      (scale _ E) (scale _ F) boundary
    have q := tetra_radial H.le ht (a/t) (b/t) (c/t) (d/t) (e/t) (f/t)
    simp only [mul_div_cancel₀ _ H.ne'] at q
    exact q.trans (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (sub_nonpos.mpr p)))
  · have zero (x : ℝ) (h : |x| ≤ t) : x = 0 :=
      abs_eq_zero.mp (le_antisymm (h.trans H.ge) (abs_nonneg _))
    norm_num [zero a A, zero b B, zero c C, zero d D, zero e E, zero f F,
      tetra, rowCost]

/-- Ordered-pair costs are listed row by row. They may leave slack. -/
theorem four_cost {a b c A d e B D f C E F : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hA : 0 ≤ A) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hf : 0 ≤ f)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (p : a+A ≤ 2) (q : b+B ≤ 2) (r : c+C ≤ 2)
    (s : d+D ≤ 2) (u : e+E ≤ 2) (v : f+F ≤ 2) :
    rowCost a b c + rowCost A d e + rowCost B D f + rowCost C E F ≤ 12 := by
  have h (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y ≤ 2) : |x-1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [hx,hy,hxy]
  have P := tetra_bound (h a A ha hA p) (h b B hb hB q) (h c C hc hC r)
    (h d D hd hD s) (h e E he hE u) (h f F hf hF v)
  unfold tetra at P
  refine le_trans ?_ P
  exact add_le_add (add_le_add (add_le_add
    (rowCost_mono ha hb hc (by linarith only) (by linarith only) (by linarith only))
    (rowCost_mono hA hd he (by linarith only [p]) (by linarith only) (by linarith only)))
    (rowCost_mono hB hD hf (by linarith only [q]) (by linarith only [s]) (by linarith only)))
    (rowCost_mono hC hE hF (by linarith only [r]) (by linarith only [u]) (by linarith only [v]))

end ExactStorage
end
