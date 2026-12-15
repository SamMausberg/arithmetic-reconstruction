import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Weight strings and finite Fourier duality

The Fourier proof uses an arbitrary finite family of adapted bases. Taking one
basis per flag of the prescribed type gives the sums in the article.
The algebraic passage from group schemes to filtered modules is not formalized.
-/

namespace Defects14

open Finset Matrix
open scoped Classical
noncomputable section

/-- Subtracting one after dilation turns the weak cut into the strict cut. -/
theorem shifted_cut {p x y : ℕ} (hp : 1 < p) (hx : 0 < x) (hy : 0 < y) :
    p * y - 1 ≤ p * (p * x - 1) ↔ y < p * x := by
  have hx' : 1 ≤ p * x := Nat.mul_pos (by omega) hx
  have hy' : 1 ≤ p * y := Nat.mul_pos (by omega) hy
  rw [Nat.mul_sub, Nat.mul_one]
  constructor
  · intro h
    by_contra! he
    have h' := Nat.mul_le_mul_left p he
    have hp2 : p ≤ p * (p * x) := by simpa using Nat.mul_le_mul_left p hx'
    omega
  · intro h
    have h' := Nat.mul_le_mul_left p (show y + 1 ≤ p * x by omega)
    rw [Nat.mul_add, Nat.mul_one] at h'
    omega

section Fourier

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] [Fintype K]

/-- A coordinate pattern, written in row, column order. -/
def Fits (H : I → I → Prop) (X : Matrix I I K) : Prop :=
  ∀ i j, ¬ H i j → X i j = 0

def dual (H : I → I → Prop) (i j : I) : Prop := ¬ H j i

def cells (H : I → I → Prop) : ℕ :=
  Fintype.card {z : I × I // H z.1 z.2}

omit [Fintype I] [DecidableEq I] [Fintype K] in
def coordinates (H : I → I → Prop) :
    {X : Matrix I I K // Fits H X} ≃ ({z : I × I // H z.1 z.2} → K) where
  toFun X z := X.val z.val.1 z.val.2
  invFun a := ⟨Matrix.of fun i j => if h : H i j then a ⟨(i,j),h⟩ else 0,
    by intro i j h; simp [h]⟩
  left_inv X := by
    apply Subtype.ext
    ext i j
    by_cases h : H i j
    · simp [h]
    · simp [h, X.property i j h]
  right_inv a := by
    funext z
    rcases z with ⟨⟨i,j⟩,h⟩
    simp [h]

omit [Fintype K] [DecidableEq I] in
theorem trace_zero {H : I → I → Prop} {X Y : Matrix I I K}
    (hx : Fits H X) (hy : Fits (dual H) Y) : (X * Y).trace = 0 := by
  simp only [trace, diag_apply, mul_apply]
  refine sum_eq_zero (fun i _ => sum_eq_zero fun j _ => ?_)
  by_cases hij : H i j
  · rw [hy j i (fun hn => hn hij), mul_zero]
  · rw [hx i j hij, zero_mul]

omit [Fintype K] in
theorem trace_unit (i j : I) (z : K) (Y : Matrix I I K) :
    (Matrix.single i j z * Y).trace = z * Y j i := by
  simp only [trace, diag_apply, mul_apply]
  rw [sum_eq_single i]
  · rw [sum_eq_single j]
    · simp
    · intro k _ h
      rw [Matrix.single_apply_of_ne _ _ _ _ _ (fun a => h a.2.symm), zero_mul]
    · simp
  · intro k _ h
    apply sum_eq_zero
    intro l _
    rw [Matrix.single_apply_of_ne _ _ _ _ _ (fun a => h a.1.symm), zero_mul]
  · simp

/-- Character orthogonality for a matrix pattern, including its cardinality.
Any nontrivial additive character suffices, including over extension fields. -/
theorem fourier_pattern (H : I → I → Prop) (Y : Matrix I I K)
    (χ : K → ℂ) (hχ : ∀ x y, χ (x+y) = χ x * χ y)
    (h0 : χ 0 = 1) (hk : ∃ a, χ a ≠ 1) :
    (∑ X : Matrix I I K, if Fits H X then χ (X * Y).trace else 0) =
      if Fits (dual H) Y then (Fintype.card K : ℂ) ^ cells H else 0 := by
  by_cases h : Fits (dual H) Y
  · rw [if_pos h]
    calc
      _ = ∑ X : Matrix I I K, if Fits H X then (1 : ℂ) else 0 := by
        refine sum_congr rfl fun X _ => ?_
        by_cases hx : Fits H X
        · rw [if_pos hx, if_pos hx, trace_zero hx h, h0]
        · simp [hx]
      _ = _ := by
        rw [sum_boole, ← Fintype.card_subtype, Fintype.card_congr (coordinates H),
          Fintype.card_fun, Nat.cast_pow]
        rfl
  rw [if_neg h]
  simp only [Fits, dual, not_forall, not_not] at h
  obtain ⟨j,i,ha,hy⟩ := h
  obtain ⟨a,haχ⟩ := hk
  let E : Matrix I I K := Matrix.single i j (a / Y j i)
  have he : Fits H E := by
    intro u v h
    exact Matrix.single_apply_of_ne i j (a / Y j i) u v (by rintro ⟨rfl,rfl⟩; exact h ha)
  have hs (X : Matrix I I K) : Fits H (E + X) ↔ Fits H X := by
    simp only [Fits, add_apply]
    constructor <;> intro g u v h <;> simpa only [he u v h, zero_add] using g u v h
  let f := fun X : Matrix I I K => if Fits H X then χ (X * Y).trace else 0
  have heq : (∑ X, f X) = χ a * (∑ X, f X) := by
    calc
      _ = ∑ X, f (E + X) := (Equiv.sum_comp (Equiv.addLeft E) f).symm
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun X _ => ?_
        unfold f
        rw [hs, add_mul, trace_add, hχ, show (E * Y).trace = a from (trace_unit i j _ Y).trans (div_mul_cancel₀ a hy)]
        split <;> simp
  exact (mul_eq_zero.mp (show (χ a - 1) * (∑ X, f X) = 0 by
    rw [sub_mul, one_mul, ← heq, sub_self])).resolve_left (sub_ne_zero.mpr haχ)

variable {J : Type*} [Fintype J]

/-- A finite family with one chosen adapted basis per index. -/
structure Bases (J I K : Type*) [Fintype I] [DecidableEq I] [Field K] where
  b : J → Matrix I I K
  c : J → Matrix I I K
  bc : ∀ f, b f * c f = 1
  cb : ∀ f, c f * b f = 1

def adapted (B C : Bases J I K) (f : J) (X : Matrix I I K) := B.c f * X * C.b f

def change (B C : Bases J I K) (f : J) : Equiv.Perm (Matrix I I K) where
  toFun := adapted B C f
  invFun X := B.b f * X * C.c f
  left_inv X := by
    unfold adapted
    dsimp only
    rw [← mul_assoc, ← mul_assoc, B.bc, one_mul, mul_assoc, C.bc, mul_one]
  right_inv X := by
    unfold adapted
    rw [← mul_assoc, ← mul_assoc, B.cb, one_mul, mul_assoc, C.cb, mul_one]

omit [Fintype K] [Fintype J] in
theorem trace_change (B C : Bases J I K) (f : J) (X Y : Matrix I I K) :
    (adapted B C f X * adapted C B f Y).trace = (X * Y).trace := by
  unfold adapted
  rw [← mul_assoc, ← mul_assoc, mul_assoc (B.c f * X) (C.b f) (C.c f),
      C.bc, mul_one, trace_mul_cycle, ← mul_assoc, B.bc, one_mul]

def flags (B C : Bases J I K) (H : I → I → Prop) (X : Matrix I I K) : ℕ :=
  #{f | Fits H (adapted B C f X)}

/-- Finite Fourier duality for counts of adapted bases modulo any chosen indexing. -/
theorem fourier_flags (B C : Bases J I K) (H : I → I → Prop) (Y : Matrix I I K)
    (χ : K → ℂ) (hχ : ∀ x y, χ (x+y) = χ x * χ y)
    (h0 : χ 0 = 1) (hk : ∃ a, χ a ≠ 1) :
    (∑ X : Matrix I I K, (flags B C H X : ℂ) * χ (X * Y).trace) =
      (Fintype.card K : ℂ) ^ cells H * (flags C B (dual H) Y : ℂ) := by
  have tally (B C : Bases J I K) (P : I → I → Prop) (X : Matrix I I K) :
      (flags B C P X : ℂ) = ∑ f, if Fits P (adapted B C f X) then (1:ℂ) else 0 := by
    rw [sum_boole]
    rfl
  simp_rw [tally, sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun f _ => ?_
  let g := fun X => if Fits H X then χ (X * adapted C B f Y).trace else 0
  calc
    _ = ∑ X, g (change B C f X) := by
      refine sum_congr rfl fun X _ => ?_
      change _ = if Fits H (adapted B C f X) then
        χ (adapted B C f X * adapted C B f Y).trace else 0
      rw [trace_change, ite_mul, one_mul, zero_mul]
    _ = ∑ X, g X := Equiv.sum_comp (change B C f) g
    _ = _ := by
      unfold g
      rw [fourier_pattern H _ χ hχ h0 hk, mul_ite, mul_one, mul_zero]

def upward (p : ℕ) (d : I → ℕ) (i j : I) : Prop := d i ≤ p * d j

def downward (p : ℕ) (d : I → ℕ) (i j : I) : Prop := p * d i ≤ d j

/-- The two matrix masks for F and V. Take C equal to the Frobenius twist of B,
and Y equal to the Frobenius twist of the coefficient matrix of V. -/
theorem weight_duality (B C : Bases J I K) (d : I → ℕ) (hd : ∀ i, 0 < d i)
    {p : ℕ} (hp : 1 < p) (Y : Matrix I I K)
    (χ : K → ℂ) (hχ : ∀ x y, χ (x+y) = χ x * χ y)
    (h0 : χ 0 = 1) (hk : ∃ a, χ a ≠ 1) :
    (∑ X : Matrix I I K,
      (flags B C (upward p fun i => p * d i - 1) X : ℂ) * χ (X * Y).trace) =
      (Fintype.card K : ℂ) ^ cells (fun i j => d i < p * d j) *
      (flags C B (downward p d) Y : ℂ) := by
  have hu : (upward p fun i => p * d i - 1) = (fun i j => d i < p * d j) := by
    funext i j
    exact propext (shifted_cut hp (hd j) (hd i))
  have hv : dual (fun i j => d i < p * d j) = downward p d := by
    funext i j
    exact propext not_lt
  rw [hu, fourier_flags B C _ Y χ hχ h0 hk, hv]

end Fourier


section Sorting

variable {R J : Type*}

/-- Compare corresponding columns after aligning two rows. At a boundary
the only unmatched edges point from a row that can decrease to one that can
increase. The other edges come in aligned pairs. -/
structure Alignment (up : R → R → Prop) (r : R → ℤ) where
  m : R → R
  inv : Function.Involutive m
  ties : ∀ x, r x = r (m x) → m x = x
  edge : ∀ x y, up x y →
    (r x ≤ r (m x) ∧ r (m y) ≤ r y) ∨
    (up (m x) (m y) ∧
      ((r x < r (m x) ∧ r y < r (m y)) ∨ (r (m x) < r x ∧ r (m y) < r y)))

/-- Constraints along rows and up columns. The columns may be any directed path. -/
structure Filling (p : ℕ) (up : R → R → Prop) (right : J → J → Prop)
    (w : R × J → ℕ) : Prop where
  across : ∀ x t u, right t u → w (x,t) ≤ w (x,u) ∧ w (x,u) ≤ p * w (x,t)
  above : ∀ x y t, up x y → p * w (x,t) ≤ w (y,t)

variable {up : R → R → Prop} {r : R → ℤ} (A : Alignment up r)

def bad (w : R × J → ℕ) (z : R × J) : Prop :=
  (r z.1 < r (A.m z.1) ∧ w (A.m z.1,z.2) < w z) ∨
  (r (A.m z.1) < r z.1 ∧ w z < w (A.m z.1,z.2))

def reorder (w : R × J → ℕ) (z : R × J) : R × J :=
  if bad A w z then (A.m z.1, z.2) else z

theorem reorder_inv (w : R × J → ℕ) : Function.Involutive (reorder A w) := by
  rintro ⟨x,t⟩
  have h : bad A w (A.m x,t) ↔ bad A w (x,t) := by
    simp only [bad, A.inv x, or_comm]
  by_cases hx : bad A w (x,t)
  · simp [reorder, hx, h, A.inv x]
  · simp [reorder, hx]

def sorted (w : R × J → ℕ) := w ∘ reorder A w

theorem at_min (w : R × J → ℕ) (x : R) (t : J) (h : r x ≤ r (A.m x)) :
    sorted A w (x,t) = min (w (x,t)) (w (A.m x,t)) := by
  rcases h.eq_or_lt with he | hl
  · simp [sorted, reorder, bad, A.ties x he]
  · simp only [sorted, Function.comp_apply, reorder, bad, hl, not_lt.mpr hl.le,
      true_and, false_and, or_false]
    split <;> simp <;> omega

theorem at_max (w : R × J → ℕ) (x : R) (t : J) (h : r (A.m x) ≤ r x) :
    sorted A w (x,t) = max (w (x,t)) (w (A.m x,t)) := by
  rcases h.eq_or_lt with he | hl
  · simp [sorted, reorder, bad, A.ties x he.symm]
  · simp only [sorted, Function.comp_apply, reorder, bad, hl, not_lt.mpr hl.le,
      true_and, false_and, false_or]
    split <;> simp <;> omega

variable {p : ℕ} {right : J → J → Prop}

theorem sorting_legal {w : R × J → ℕ} (h : Filling p up right w) :
    Filling p up right (sorted A w) := by
  constructor
  · intro x t u ha
    obtain ⟨h₁, h₂⟩ := h.across x t u ha
    obtain ⟨h₃, h₄⟩ := h.across (A.m x) t u ha
    rcases le_total (r x) (r (A.m x)) with hx | hx
    · rw [at_min A w x t hx, at_min A w x u hx, ← Nat.mul_min_mul_left]
      exact ⟨min_le_min h₁ h₃, min_le_min h₂ h₄⟩
    · rw [at_max A w x t hx, at_max A w x u hx, ← Nat.mul_max_mul_left]
      exact ⟨max_le_max h₁ h₃, max_le_max h₂ h₄⟩
  · intro x y t he
    have h₁ := h.above x y t he
    rcases A.edge x y he with ⟨hx,hy⟩ | ⟨hf,⟨hx,hy⟩|⟨hx,hy⟩⟩
    · rw [at_min A w x t hx, at_max A w y t hy]
      exact (Nat.mul_le_mul_left p (min_le_left _ _)).trans (h₁.trans (le_max_left _ _))
    · rw [at_min A w x t hx.le, at_min A w y t hy.le, ← Nat.mul_min_mul_left]
      exact min_le_min h₁ (h.above _ _ _ hf)
    · rw [at_max A w x t hx.le, at_max A w y t hy.le, ← Nat.mul_max_mul_left]
      exact max_le_max h₁ (h.above _ _ _ hf)

def term (r : R → ℤ) (w : R × J → ℕ) (z : R × J) : ℤ := r z.1 * w z

theorem pair_improves (w : R × J → ℕ) (z : R × J) (h : bad A w z) :
    term r w z + term r w (reorder A w z) <
    term r (sorted A w) z + term r (sorted A w) (reorder A w z) := by
  simp only [term, sorted, Function.comp_apply, reorder_inv A w z]
  rw [show reorder A w z = (A.m z.1,z.2) from if_pos h]
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have h₃ : (w (A.m z.1,z.2) : ℤ) < w z := by omega
    linarith only [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₃)]
  · have h₃ : (w z : ℤ) < w (A.m z.1,z.2) := by omega
    linarith only [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₃)]

variable [Fintype R] [Fintype J]

def score (r : R → ℤ) (w : R × J → ℕ) : ℤ := ∑ z, term r w z

theorem improves {w : R × J → ℕ} {z : R × J} (h : bad A w z) :
    score r w < score r (sorted A w) := by
  let e := Function.Involutive.toPerm _ (reorder_inv A w)
  have hs :
      (∑ y, (term r w y + term r w (e y))) <
      ∑ y, (term r (sorted A w) y + term r (sorted A w) (e y)) := by
    refine sum_lt_sum ?_ ⟨z, mem_univ _, pair_improves A w z h⟩
    intro y _
    by_cases hy : bad A w y
    · exact (pair_improves A w y hy).le
    · have hf : e y = y := if_neg hy
      rw [hf, show term r (sorted A w) y = term r w y by simp [term,sorted,reorder,hy]]
  simp only [sum_add_distrib, Equiv.sum_comp] at hs
  unfold score
  omega

/-- One permutation of all entries simultaneously sorts every permitted alignment. -/
theorem arrange (r : R → ℤ) {w : R × J → ℕ} (h : Filling p up right w) :
    ∃ e : Equiv.Perm (R × J), Filling p up right (w ∘ e) ∧
      ∀ A : Alignment up r, ∀ x t, r x < r (A.m x) → w (e (x,t)) ≤ w (e (A.m x,t)) := by
  let choices := univ.filter fun e : Equiv.Perm (R × J) => Filling p up right (w ∘ e)
  have hn : choices.Nonempty :=
    ⟨Equiv.refl _, mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨e, he, hmax⟩ := exists_max_image choices (fun e => score r (w ∘ e)) hn
  have hw := (mem_filter.mp he).2
  refine ⟨e, hw, ?_⟩
  intro A x t hr
  by_contra! hlt
  let f := (Function.Involutive.toPerm _ (reorder_inv A (w ∘ e))).trans e
  have hf : f ∈ choices := mem_filter.mpr ⟨mem_univ _, sorting_legal A hw⟩
  exact (not_lt.mpr (hmax f hf)) (improves A (w:=w ∘ e) (z:=(x,t)) (Or.inl ⟨hr,hlt⟩))


end Sorting


section Rectangles

variable {n : ℕ} {L : Fin n → ℕ}

/-- The bottom row of each rectangle has index zero. -/
abbrev Row (L : Fin n → ℕ) := Σ a, Fin (L a)

def higher (x y : Row L) : Prop := x.1 = y.1 ∧ x.2.val < y.2.val

def «priority» (x : Row L) : ℤ :=
  (2 * (x.2.val : ℤ) - L x.1) * ((n : ℤ) + 1) + x.1.val

/-- Align rectangle a, beginning at its bottom row, with b starting at row d.
The first rectangle covers every remaining row of the second. -/
structure Slide (L : Fin n → ℕ) (a b : Fin n) (d : ℕ) : Prop where
  ne : a ≠ b
  cover : L b ≤ L a + d
  tie : d = 0 → L b = L a → a < b

namespace Slide
variable {a b : Fin n} {d : ℕ} (S : Slide L a b d)

def move (S : Slide L a b d) : Row L → Row L
  | ⟨c,u⟩ =>
    if ha : c = a ∧ u.val + d < L b then ⟨b, ⟨u.val + d, ha.2⟩⟩
    else if hb : c = b ∧ d ≤ u.val then
      ⟨a, ⟨u.val - d, by have h := S.cover; have hu := congrArg L hb.1; omega⟩⟩
    else ⟨c,u⟩

theorem left (u : Fin (L a)) (h : u.val + d < L b) :
    S.move ⟨a,u⟩ = ⟨b, ⟨u.val + d, h⟩⟩ := by
  simp [move, h]

theorem right (v : Fin (L b)) (h : d ≤ v.val) :
    S.move ⟨b,v⟩ = ⟨a, ⟨v.val - d, by have := S.cover; omega⟩⟩ := by
  simp [move, h, Ne.symm S.ne]

theorem out (c : Fin n) (u : Fin (L c)) (ha : c = a → L b ≤ u.val + d)
    (hb : c = b → u.val < d) : S.move ⟨c,u⟩ = ⟨c,u⟩ := by
  have h₁ : ¬ (c = a ∧ u.val + d < L b) := fun h => (ha h.1).not_gt h.2
  have h₂ : ¬ (c = b ∧ d ≤ u.val) := fun h => (hb h.1).not_ge h.2
  simp [move, h₁, h₂]

include S in
theorem rank (u : Fin (L a)) (v : Fin (L b)) (h : u.val + d = v.val) :
    «priority» (L:=L) ⟨a,u⟩ < «priority» (L:=L) ⟨b,v⟩ := by
  simp only [«priority»]
  have h₁ := S.cover
  by_cases ht : d = 0 ∧ L b = L a
  · have := S.tie ht.1 ht.2
    rw [← h, ht.1, Nat.add_zero, ht.2]
    omega
  · have hh : 1 ≤ (2 * (v.val : ℤ) - L b) - (2 * (u.val : ℤ) - L a) := by omega
    have hh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ (n : ℤ) + 1 by omega)
    have hb : (a.val : ℤ) < (n : ℤ) := by omega
    have hb' : 0 ≤ (b.val : ℤ) := by omega
    linarith only [hh', hb, hb']

theorem m_inv : Function.Involutive S.move := by
  rintro ⟨c,u⟩
  by_cases ha : c = a ∧ u.val + d < L b
  · rcases ha with ⟨rfl, hu⟩
    rw [S.left _ hu, S.right _ (by simp)]
    simp
  by_cases hb : c = b ∧ d ≤ u.val
  · rcases hb with ⟨rfl, hu⟩
    rw [S.right _ hu, S.left _ (by simp only; omega)]
    simp [Nat.sub_add_cancel hu]
  rw [S.out c u (by intro; by_contra!; exact ha (by tauto))
      (by intro; by_contra!; exact hb (by tauto))]
  exact S.out c u (by intro; by_contra!; exact ha (by tauto))
      (by intro; by_contra!; exact hb (by tauto))

theorem m_ties (x : Row L) (h : «priority» x = «priority» (S.move x)) : S.move x = x := by
  rcases x with ⟨c,u⟩
  by_cases ha : c = a ∧ u.val + d < L b
  · rcases ha with ⟨rfl, hu⟩
    rw [S.left _ hu] at h
    exact ((S.rank u _ (by rfl)).ne h).elim
  by_cases hb : c = b ∧ d ≤ u.val
  · rcases hb with ⟨rfl, hu⟩
    rw [S.right _ hu] at h
    exact ((S.rank _ u (by simp [Nat.sub_add_cancel hu])).ne h.symm).elim
  exact S.out c u (by intro; by_contra!; exact ha (by tauto))
      (by intro; by_contra!; exact hb (by tauto))


theorem left_rank (u : Fin (L a)) (h : u.val + d < L b) :
    «priority» (L:=L) ⟨a,u⟩ < «priority» (S.move ⟨a,u⟩) := by
  rw [S.left _ h]
  apply S.rank; rfl

theorem right_rank (v : Fin (L b)) (h : d ≤ v.val) :
    «priority» (S.move ⟨b,v⟩) < «priority» (L:=L) ⟨b,v⟩ := by
  rw [S.right _ h]
  apply S.rank; simp [Nat.sub_add_cancel h]

def align : Alignment (higher (L:=L)) «priority» where
  m := S.move
  inv := S.m_inv
  ties := S.m_ties
  edge := by
    rintro ⟨c,u⟩ ⟨c',v⟩ ⟨he,hv⟩
    change c = c' at he
    subst c'
    change u.val < v.val at hv
    by_cases ha : c = a
    · subst c
      by_cases h : v.val + d < L b
      · have hu : u.val + d < L b := by omega
        refine Or.inr ⟨?_, Or.inl ⟨S.left_rank _ hu,S.left_rank _ h⟩⟩
        rw [S.left _ hu, S.left _ h]
        exact ⟨rfl,Nat.add_lt_add_right hv d⟩
      · refine Or.inl ⟨?_, ?_⟩
        · by_cases hu : u.val + d < L b
          · exact (S.left_rank _ hu).le
          rw [S.out _ _ (by omega) (fun h' => (S.ne h').elim)]
        · rw [S.out _ _ (by omega) (fun h' => (S.ne h').elim)]
    by_cases hb : c = b
    · subst c
      by_cases h : d ≤ u.val
      · have hv' : d ≤ v.val := by omega
        refine Or.inr ⟨?_, Or.inr ⟨S.right_rank _ h,S.right_rank _ hv'⟩⟩
        rw [S.right _ h, S.right _ hv']
        exact ⟨rfl,show u.val - d < v.val - d by omega⟩
      · refine Or.inl ⟨?_, ?_⟩
        · rw [S.out _ _ (fun h' => (ha h').elim) (by omega)]
        · by_cases hv' : d ≤ v.val
          · exact (S.right_rank _ hv').le
          rw [S.out _ _ (fun h' => (ha h').elim) (by omega)]
    left
    rw [S.out c u (fun h => (ha h).elim) (fun h => (hb h).elim),
        S.out c v (fun h => (ha h).elim) (fun h => (hb h).elim)]
    exact ⟨le_rfl,le_rfl⟩

end Slide

/-- The rectangle lemma. The vertical constraints compare all pairs of rows
in a column, equivalently consecutive pairs since p is positive. -/
theorem rectangles {J : Type*} [Fintype J] {p : ℕ} (hp : 1 ≤ p)
    {right : J → J → Prop} {w : Row L × J → ℕ} (hw : Filling p higher right w) :
    ∃ e : Equiv.Perm (Row L × J), Filling p higher right (w ∘ e) ∧
      ∀ (a b : Fin n) (u : Fin (L a)) (v : Fin (L b)) (t : J),
        u.val ≤ v.val → L b - v.val ≤ L a - u.val →
        (u.val = v.val → L a = L b → a ≤ b) →
        w (e (⟨a,u⟩,t)) ≤ w (e (⟨b,v⟩,t)) := by
  obtain ⟨e,he,hs⟩ := arrange «priority» hw
  refine ⟨e,he,?_⟩
  intro a b u v t h₁ h₂ h₃
  by_cases h : a = b
  · subst b
    rcases h₁.eq_or_lt with heq | hlt
    · rw [Fin.ext heq]
    have hu := he.above ⟨a,u⟩ ⟨a,v⟩ t ⟨rfl,hlt⟩
    exact (Nat.le_mul_of_pos_left _ hp).trans hu
  let S : Slide L a b (v.val - u.val) :=
    ⟨h, by omega, fun hv hl => lt_of_le_of_ne (h₃ (by omega) hl.symm) h⟩
  have hv : u.val + (v.val - u.val) < L b := by omega
  have hsort := hs S.align ⟨a,u⟩ t (S.left_rank _ hv)
  have hm : S.align.m ⟨a,u⟩ = ⟨b,v⟩ := by
    change S.move ⟨a,u⟩ = _
    rw [S.left _ hv]
    have : (⟨u.val + (v.val - u.val), hv⟩ : Fin (L b)) = v := Fin.ext (by simp; omega)
    rw [this]
  rwa [hm] at hsort


end Rectangles


section Matching

/-- Offset for the three types of items. The target of the encoded
instance is 7 * (8*t), and the common shift on the items is 2 * (8*t). -/
def itemSize (t x : ℕ) (r : ℤ) : ℤ := 8 * x + r + 16 * t

def tag (r : ℤ) : Prop := r = 1 ∨ r = 2 ∨ r = -3

theorem size_bounds {t x : ℕ} (hx : 0 < x) (ht : x < t) {r : ℤ} (hr : tag r) :
    56 * (t : ℤ) < 4 * itemSize t x r ∧ 2 * itemSize t x r < 56 * t := by
  unfold tag at hr
  unfold itemSize
  omega

/-- Sorted by type, an encoded triple meets the target iff its items come
from the three different sets and its original sum meets the old target. -/
theorem matching_triple (t x y z : ℕ) {r s u : ℤ} (hr : tag r) (hs : tag s)
    (hu : tag u) (hrs : r ≤ s) (hsu : s ≤ u) :
    itemSize t x r + itemSize t y s + itemSize t z u = 56 * t ↔
    r = -3 ∧ s = 1 ∧ u = 2 ∧ x+y+z = t := by
  unfold tag at hr hs hu
  unfold itemSize
  omega

end Matching

end
end Defects14
