import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Theorem C of the factor paper. The labels of the finite type are the
columns of C after the two improvement steps have stopped. The rank
bounds, trace identities, monotonicity and cap on the projection entries
are inputs. The weighted argument below produces the pair of columns.
-/

namespace Sharp17

open Finset

variable {ι : Type*} [Fintype ι]

/-- If every vertex reaches more than half the total weight, two arrows
must point in opposite directions along the same edge. -/
theorem mutualArrows (w : ι → ℝ) (N : ι → Finset ι)
    (hn : ∀ i, 0 ≤ w i) (hd : 0 < ∑ i, w i)
    (hloop : ∀ i, i ∉ N i)
    (hmajor : ∀ i, (∑ j, w j) / 2 < ∑ j ∈ N i, w j) :
    ∃ i j, i ≠ j ∧ j ∈ N i ∧ i ∈ N j := by
  classical
  by_contra! no
  let f (i j : ι) := if j ∈ N i then w i * w j else 0
  have edge (i j : ι) : f i j + f j i ≤ w i * w j := by
    by_cases h : j ∈ N i
    · have ne : i ≠ j := fun e => hloop i (e ▸ h)
      have rev := no i j ne h
      simp [f, h, rev]
    · by_cases h' : i ∈ N j
      · simp [f, h, h', mul_comm]
      · simpa [f, h, h'] using (mul_nonneg (hn i) (hn j))
  have upper : (∑ i, ∑ j, (f i j + f j i)) ≤ ∑ i, ∑ j, w i * w j :=
    sum_le_sum (fun i _ => sum_le_sum (fun j _ => edge i j))
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at upper
  have reverse : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
  rw [reverse] at upper
  have row (i : ι) : (∑ j, f i j) = w i * ∑ j ∈ N i, w j := by
    simp only [f, ← sum_filter, mul_sum]
    simp
  have somepos : ∃ i, 0 < w i := by
    by_contra! h
    exact hd.not_ge (sum_nonpos (fun i _ => h i))
  obtain ⟨i, hi⟩ := somepos
  have lower : (∑ i, w i * ((∑ j, w j) / 2)) < ∑ i, ∑ j, f i j := by
    simp_rw [row]
    exact sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hmajor j).le (hn j))
      ⟨i, mem_univ i, mul_lt_mul_of_pos_left (hmajor i) hi⟩
  rw [← sum_mul] at lower
  linarith only [upper, lower]

/-- r = m + 1, t counts the labels outside C. The rank k' is that of
the extension which uses the deletion values on the outside. -/
theorem half {n r t k k' h size : ℝ} (large : 2*r < n)
    (extend : k + t/2 ≤ k')
    (pair : n - t - size + 2 * (h + k' - k) ≤ r + k') :
    (n-t-2*k)/2 < size-2*h ∧ (n-t-2*k + (n-2*r))/2 ≤ size-2*h := by
  constructor <;> linarith

/-- The shared columns still have a positive excess over twice their rank. -/
theorem intersection {d a x y u z : ℝ} (left : (d+a)/2 ≤ x) (right : (d+a)/2 ≤ y)
    (pruned : u ≤ d) (supermodular : x+y ≤ z+u) : a ≤ z := by
  linarith

/-- Projector entry p is measured on all columns, q on the agreement
sets S. Their sums are the corresponding ranks. -/
theorem shortPair (S : ι → Finset ι) (p : ι → ℝ) (q : ι → ι → ℝ)
    {k : ℝ} (h : ι → ℝ)
    (noSelf : ∀ i, i ∉ S i)
    (fullTrace : (∑ j, p j) = k)
    (localTrace : ∀ i, (∑ j ∈ S i, q i j) = h i)
    (cap : ∀ j, p j ≤ 1/2)
    (mono : ∀ i, ∀ j ∈ S i, p j ≤ q i j)
    (pos : 2*k < Fintype.card ι)
    (major : ∀ i, ((Fintype.card ι : ℝ) - 2*k)/2 < (S i).card - 2*h i) :
    ∃ i j, i ≠ j ∧ j ∈ S i ∧ q i j < 1/2 ∧ i ∈ S j ∧ q j i < 1/2 := by
  classical
  let w (j : ι) := 1 - 2*p j
  let N (i : ι) := (S i).filter (fun j => q i j < 1/2)
  have nonneg (j : ι) : 0 ≤ w j := by dsimp [w]; linarith [cap j]
  have total : (∑ j, w j) = (Fintype.card ι : ℝ) - 2*k := by
    simp [w, sum_sub_distrib, ← mul_sum, fullTrace]
  have score (i : ι) : ((∑ j, w j) / 2) < ∑ j ∈ N i, w j := by
    rw [total]
    apply (major i).trans_le
    have localSum : ((S i).card : ℝ) - 2*h i = ∑ j ∈ S i, (1 - 2*q i j) := by
      simp [sum_sub_distrib, ← mul_sum, localTrace]
    rw [localSum]
    dsimp [N]
    rw [sum_filter]
    apply sum_le_sum
    intro j hj
    split
    · dsimp [w]
      linarith [mono i j hj]
    · linarith
  have noLoop (i : ι) : i ∉ N i := fun hmem => noSelf i (mem_filter.mp hmem).1
  obtain ⟨i,j,ne,hj,hi⟩ := mutualArrows w N nonneg (by rw [total]; linarith) noLoop score
  exact ⟨i,j,ne,(mem_filter.mp hj).1,(mem_filter.mp hj).2,
    (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩

noncomputable def excess (ρ : Finset ι → ℝ) (Y : Finset ι) : ℝ :=
  (Y.card : ℝ) - 2 * ρ Y

variable [DecidableEq ι]

omit [Fintype ι] in
lemma excess_supermod (ρ : Finset ι → ℝ)
    (submod : ∀ X Y, ρ (X ∪ Y) + ρ (X ∩ Y) ≤ ρ X + ρ Y) (X Y : Finset ι) :
    excess ρ X + excess ρ Y ≤ excess ρ (X ∩ Y) + excess ρ (X ∪ Y) := by
  have card : ((X ∪ Y).card : ℝ) + (X ∩ Y).card = (X.card : ℝ) + Y.card := by
    exact_mod_cast card_union_add_card_inter X Y
  unfold excess
  linarith [submod X Y]

omit [Fintype ι] in
lemma rank_drop (ρ : Finset ι → ℝ) (S : ι → Finset ι)
    (mono : ∀ X Y, X ⊆ Y → ρ X ≤ ρ Y)
    (submod : ∀ X Y, ρ (X ∪ Y) + ρ (X ∩ Y) ≤ ρ X + ρ Y)
    (fresh : ∀ i, ρ (S i) + 1 ≤ ρ (insert i (S i))) {i : ι} {Y : Finset ι}
    (mem : i ∈ Y) : ρ (Y ∩ S i) + 1 ≤ ρ Y := by
  have sub : insert i (S i) ⊆ Y ∪ S i :=
    insert_subset (mem_union_left _ mem) subset_union_right
  linarith only [fresh i, mono _ _ sub, submod Y (S i)]

omit [Fintype ι] in
/-- Repeated intersections cost at most g each and drop rank by at
least one each. No choice of order for removing the labels is required. -/
theorem descent (ρ : Finset ι → ℝ) (S : ι → Finset ι)
    (empty : ρ ∅ = 0)
    (mono : ∀ X Y, X ⊆ Y → ρ X ≤ ρ Y)
    (submod : ∀ X Y, ρ (X ∪ Y) + ρ (X ∩ Y) ≤ ρ X + ρ Y)
    (fresh : ∀ i, ρ (S i) + 1 ≤ ρ (insert i (S i)))
    {d g : ℝ} (ng : 0 ≤ g)
    (peak : ∀ Y, excess ρ Y ≤ d)
    (agreement : ∀ i, d-g ≤ excess ρ (S i)) (Y : Finset ι) :
    excess ρ Y ≤ ρ Y * g := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    by_cases hem : Y = ∅
    · simp [hem, excess, empty]
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hem
    have drop := rank_drop ρ S mono submod fresh hi
    have proper : Y ∩ S i ⊂ Y := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, ?_⟩
      intro eq
      rw [eq] at drop
      linarith
    have inc := mul_le_mul_of_nonneg_right drop ng
    linarith only [inc, ih _ proper, peak (Y ∪ S i), agreement i,
      excess_supermod ρ submod Y (S i)]

/-- The output h is the rank on the shared columns. In the factor
problem n is the order, r is m+1 and g = (d-(n-2r))/2. -/
theorem staircase (ρ : Finset ι → ℝ) (S : ι → Finset ι)
    (empty : ρ ∅ = 0)
    (mono : ∀ X Y, X ⊆ Y → ρ X ≤ ρ Y)
    (submod : ∀ X Y, ρ (X ∪ Y) + ρ (X ∩ Y) ≤ ρ X + ρ Y)
    (fresh : ∀ i, ρ (S i) + 1 ≤ ρ (insert i (S i)))
    {n r d g : ℝ} (large : 2*r < n)
    (ng : 0 ≤ g) (budget : ρ univ + g ≤ r)
    (gap : d - 2*g = n - 2*r)
    (peak : ∀ Y, excess ρ Y ≤ d)
    (agreement : ∀ i, d-g ≤ excess ρ (S i))
    {i j : ι} (edge : i ∈ S j) :
    let B := S i ∩ S j
    let h := ρ B
    0 < h ∧ n ≤ (h+2)*(r-h) ∧ h+n-(B.card : ℝ)-1 ≤ 2*r-1-h := by
  let B := S i ∩ S j
  have low : n - 2*r ≤ excess ρ B := by
    dsimp [B]
    linarith only [gap, peak (S i ∪ S j), agreement i, agreement j,
      excess_supermod ρ submod (S i) (S j)]
  have high := descent ρ S empty mono submod fresh ng peak agreement B
  have pos : 0 < ρ B := by
    by_contra! bad
    linarith only [large, low, high, mul_nonpos_of_nonpos_of_nonneg bad ng]
  have drop : ρ B + 1 ≤ ρ (S j) := by
    dsimp [B]
    rw [inter_comm]
    exact rank_drop ρ S mono submod fresh edge
  have cost : g ≤ r - ρ B - 2 := by
    linarith only [budget, drop, fresh j, mono _ _ (subset_univ (insert j (S j)))]
  refine ⟨pos, ?_, ?_⟩
  · change n ≤ (ρ B+2)*(r-ρ B)
    linarith only [low, high, mul_le_mul_of_nonneg_left cost pos.le]
  · change ρ B+n-(B.card : ℝ)-1 ≤ 2*r-1-ρ B
    unfold excess at low
    linarith only [low]

/-! The local argument uses vectors on the whole set of labels.
A symmetric form is specified by its evaluation and linearity in the
second argument. The sign hypothesis on each deletion is the
perpendicular-space consequence of having one negative eigenvalue. -/

abbrev Vec (α : Type*) := α → ℝ

structure Pairing (α : Type*) where
  eval : Vec α → Vec α → ℝ
  sym : ∀ u v, eval u v = eval v u
  linear : ∀ (u v w : Vec α) (b c : ℝ),
    eval u (fun l => b*v l + c*w l) = b*eval u v + c*eval u w

def carried (C : Finset ι) (x : Vec ι) : Prop := ∀ l, l ∉ C → x l = 0

def oneNegative (A : Pairing ι) : Prop :=
  ∀ a z, A.eval a ≠ 0 → A.eval a a ≤ 0 → A.eval a z = 0 → 0 ≤ A.eval z z

noncomputable def mass (y x : Vec ι) : ℝ := ∑ l, y l * x l ^ 2

noncomputable def outside (C : Finset ι) (x : Vec ι) : Vec ι :=
  fun l => if l ∈ C then 0 else x l

noncomputable def unitAt (i : ι) : Vec ι := fun l => if l = i then 1 else 0

noncomputable def blend (u v : Vec ι) (b c : ℝ) : Vec ι :=
  fun l => b * u l + c * v l

omit [Fintype ι] [DecidableEq ι] in
lemma perpendicular_choice (T : Pairing ι) (a u v : Vec ι) :
    ∃ b c : ℝ, (b ≠ 0 ∨ c ≠ 0) ∧ T.eval a (blend u v b c) = 0 := by
  by_cases hv : T.eval a v = 0
  · exact ⟨0,1,Or.inr one_ne_zero, by unfold blend; rw [T.linear, hv]; ring⟩
  · exact ⟨T.eval a v, -T.eval a u, Or.inl hv, by unfold blend; rw [T.linear]; ring⟩

omit [Fintype ι] in
/-- The change of representative moves the vector into the agreement
set plus i. Its square in the deletion decreases by exactly b² y_i. -/
theorem deletionBound (T A : Pairing ι) (C : Finset ι) (i : ι) (yi : ℝ)
    (miss : i ∉ C) (sign : oneNegative A)
    (diag : ∀ z, carried (insert i C) z →
      A.eval z z = T.eval z z - yi * z i ^ 2)
    (a u v : Vec ι) (b c : ℝ)
    (agr : A.eval a = T.eval a) (nz : T.eval a ≠ 0)
    (bad : T.eval a a ≤ 0) (column : ∀ z, T.eval z u = T.eval z (unitAt i))
    (other : carried C v)
    (orth : T.eval a (blend (outside C u) v b c) = 0) :
    yi * b ^ 2 ≤ T.eval (blend (outside C u) v b c) (blend (outside C u) v b c) := by
  let x := blend (outside C u) v b c
  let z := blend x (blend (unitAt i) u 1 (-1)) 1 b
  have same (s : Vec ι) : T.eval s z = T.eval s x := by
    unfold z blend
    rw [T.linear, T.linear, column s]
    ring
  have supp : carried (insert i C) z := by
    intro l hl
    have h : l ≠ i ∧ l ∉ C := by simpa using hl
    simp [z, x, blend, unitAt, outside, h.1, h.2, other l h.2]
  have atI : z i = b := by
    simp [z, x, blend, unitAt, outside, miss, other i miss]
    ring
  have lo := sign a z (by rwa [agr]) (by rwa [agr]) (by rw [agr, same]; exact orth)
  have eq : T.eval z z = T.eval x x := by rw [same, T.sym z x, same]
  rw [diag z supp, eq, atI] at lo
  exact sub_nonneg.mp lo

/-- Dropping the intersection makes the coefficient lists disjoint,
so the two costs add without any cross term. -/
theorem disjointCost (C D : Finset ι) (y u v : Vec ι) (b c : ℝ)
    (nonneg : ∀ l, 0 ≤ y l) (hu : carried D u) (hv : carried C v) :
    mass y (blend (outside C u) (outside D v) b c) ≤
      b^2 * mass y u + c^2 * mass y v := by
  unfold mass
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro l _
  have h1 := mul_nonneg (sq_nonneg b) (mul_nonneg (nonneg l) (sq_nonneg (u l)))
  have h2 := mul_nonneg (sq_nonneg c) (mul_nonneg (nonneg l) (sq_nonneg (v l)))
  by_cases ic : l ∈ C
  · by_cases id' : l ∈ D
    · simp [blend, outside, ic, id']
      exact add_nonneg h1 h2
    · simp [blend, outside, ic, id', hu l id']
      apply le_of_eq
      ring
  · by_cases id' : l ∈ D
    · simp [blend, outside, ic, id', hv l ic]
      apply le_of_eq
      ring
    · simp [blend, outside, ic, id', hv l ic, hu l id']

/-- Two short representations force the common restricted block to
have positive square on every vector outside the full radical. -/
theorem commonBlock (T A B : Pairing ι) (C D : Finset ι) (i j : ι)
    (y u v : Vec ι) (nonneg : ∀ l, 0 ≤ y l)
    (upper : ∀ x, T.eval x x ≤ mass y x)
    (mi : i ∉ C) (mj : j ∉ D)
    (signA : oneNegative A) (signB : oneNegative B)
    (diagA : ∀ z, carried (insert i C) z →
      A.eval z z = T.eval z z - y i * z i ^ 2)
    (diagB : ∀ z, carried (insert j D) z →
      B.eval z z = T.eval z z - y j * z j ^ 2)
    (agrA : ∀ a, carried C a → A.eval a = T.eval a)
    (agrB : ∀ a, carried D a → B.eval a = T.eval a)
    (hu : carried D u) (hv : carried C v)
    (colI : ∀ z, T.eval z u = T.eval z (unitAt i))
    (colJ : ∀ z, T.eval z v = T.eval z (unitAt j))
    (smallI : mass y u < y i / 2) (smallJ : mass y v < y j / 2) :
    ∀ a, carried (C ∩ D) a → T.eval a ≠ 0 → 0 < T.eval a a := by
  intro a ha nz
  by_contra! bad
  obtain ⟨b,c,someCoeff,orth⟩ := perpendicular_choice T a (outside C u) (outside D v)
  have suppU : carried D (outside C u) := by
    intro l hl
    simp [outside, hu l hl]
  have suppV : carried C (outside D v) := by
    intro l hl
    simp [outside, hv l hl]
  have agreeA := agrA a (fun l hl => ha l (fun h => hl (mem_inter.mp h).1))
  have agreeB := agrB a (fun l hl => ha l (fun h => hl (mem_inter.mp h).2))
  have rev : blend (outside D v) (outside C u) c b = blend (outside C u) (outside D v) b c := by
    funext l
    exact add_comm _ _
  have loI := deletionBound T A C i (y i) mi signA diagA a u (outside D v) b c
    agreeA nz bad colI suppV orth
  have loJ := deletionBound T B D j (y j) mj signB diagB a v (outside C u) c b
    agreeB nz bad colJ suppU (by rw [rev]; exact orth)
  rw [rev] at loJ
  have hi := (upper _).trans (disjointCost C D y u v b c nonneg hu hv)
  rcases someCoeff with hb | hc
  · linarith only [hi, loI, loJ, mul_lt_mul_of_pos_left smallI (sq_pos_of_ne_zero hb),
      mul_le_mul_of_nonneg_left smallJ.le (sq_nonneg c)]
  · linarith only [hi, loI, loJ, mul_lt_mul_of_pos_left smallJ (sq_pos_of_ne_zero hc),
      mul_le_mul_of_nonneg_left smallI.le (sq_nonneg b)]

end Sharp17
