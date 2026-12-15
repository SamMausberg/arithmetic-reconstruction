import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit vectors for the sharp lower examples

The same family of vectors gives the group centers and the regular
simplex in one group. All calculations are in real coordinate spaces
with their usual dot products.
-/

noncomputable section

namespace FactorLower16

section Cloud

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- One special point and one ordinary point per coordinate. -/
def point (β : ℝ) : Option N → N → ℝ
  | none => fun _ => -β
  | some i =>
    let a := Real.sqrt (1 + β * Fintype.card N)
    Pi.single i a - (fun _ => β / (a + 1))

omit [DecidableEq N] in
lemma dot_const (x y : ℝ) :
    (fun _ : N => x) ⬝ᵥ (fun _ : N => y) = (Fintype.card N : ℝ) * (x*y) := by
  simp [dotProduct]

lemma coefficients (β n : ℝ) (hb : 0 ≤ β) (hn : 0 ≤ n) :
    let a := Real.sqrt (1 + β*n)
    let t := β / (a+1)
    a^2 = 1 + β*n ∧ a - n*t = 1 ∧ n*t^2 - 2*a*t = -β := by
  let a := Real.sqrt (1 + β*n)
  let t := β / (a+1)
  have ha : a^2 = 1 + β*n := Real.sq_sqrt (by nlinarith)
  have hp : 0 < a + 1 := by
    have : 0 ≤ a := Real.sqrt_nonneg _
    linarith
  have ht : t*(a+1) = β := div_mul_cancel₀ _ hp.ne'
  have h : a - n*t = 1 := by
    apply mul_right_cancel₀ hp.ne'
    nlinarith [congrArg (fun x : ℝ => n*x) ht]
  refine ⟨ha,h,?_⟩
  change n*t^2 - 2*a*t = -β
  nlinarith [congrArg (fun x : ℝ => x*t) h]

/-- All distinct points have dot product −β. The special point has
squared norm nβ² and the others have squared norm 1+(n−1)β. -/
theorem point_gram (β : ℝ) (hb : 0 ≤ β) (i j : Option N) :
    point β i ⬝ᵥ point β j =
      (if i=j then (if i=none then β else 1) * (1+β*Fintype.card N) else 0) - β := by
  obtain ⟨hs,h,t⟩ := coefficients β (Fintype.card N) hb (Nat.cast_nonneg _)
  cases i with
  | none =>
    cases j with
    | none =>
      simp only [point, dot_const, if_true]
      ring
    | some j =>
      simp only [point, dotProduct_sub, dotProduct_single, dot_const,
        reduceCtorEq, if_false]
      nlinarith [congrArg (fun x : ℝ => x*β) h]
  | some i =>
    cases j with
    | none =>
      simp only [point, sub_dotProduct, single_dotProduct, dot_const,
        reduceCtorEq, if_false]
      nlinarith [congrArg (fun x : ℝ => x*β) h]
    | some j =>
      simp only [point, sub_dotProduct, dotProduct_sub, single_dotProduct,
        dotProduct_single, dot_const, Option.some.injEq, reduceCtorEq,
        if_false, one_mul, Pi.sub_apply, Pi.single_apply]
      by_cases hij : i=j
      · rw [if_pos hij, if_pos hij.symm]
        nlinarith
      rw [if_neg hij, if_neg (Ne.symm hij)]
      nlinarith

end Cloud
section Tags

variable {J : Type*} [DecidableEq J]

/-- Use a member o of a finite set as the special point. -/
def tag (s : Finset J) (o i : J) : Option ↥(s.erase o) :=
  if h : i ∈ s.erase o then some ⟨i,h⟩ else none

lemma tag_none {s : Finset J} {i : J} (hi : i ∈ s) (o : J) :
    tag s o i = none ↔ i=o := by
  by_cases h : i=o
  · subst i
    simp [tag]
  have hin := Finset.mem_erase.mpr ⟨h,hi⟩
  simp [tag, hin, h]

lemma tag_inj {s : Finset J} {i j : J} (hi : i ∈ s) (hj : j ∈ s) (o : J) :
    tag s o i = tag s o j ↔ i=j := by
  constructor
  · intro he
    by_cases hio : i=o
    · exact hio.trans ((tag_none hj o).mp (he.symm.trans ((tag_none hi o).mpr hio))).symm
    by_cases hjo : j=o
    · exact ((tag_none hi o).mp (he.trans ((tag_none hj o).mpr hjo))).trans hjo.symm
    rw [tag, tag, dif_pos (Finset.mem_erase.mpr ⟨hio,hi⟩),
        dif_pos (Finset.mem_erase.mpr ⟨hjo,hj⟩)] at he
    exact congrArg Subtype.val (Option.some.inj he)
  · exact fun he => congrArg _ he

theorem tag_gram {s : Finset J} {i j o : J}
    (hi : i ∈ s) (hj : j ∈ s) (ho : o ∈ s) (β : ℝ) (hb : 0 ≤ β) :
    point β (tag s o i) ⬝ᵥ point β (tag s o j) =
      (if i=j then (if i=o then β else 1) * (1+β*(s.card-1:ℝ)) else 0) - β := by
  have hcard : (Fintype.card ↥(s.erase o) : ℝ) = (s.card : ℝ)-1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem ho,
      Nat.cast_sub (Finset.card_pos.mpr ⟨o,ho⟩), Nat.cast_one]
  rw [point_gram β hb, hcard]
  simp only [tag_inj hi hj, tag_none hi]

end Tags

lemma dot_blocks {N H : Type*} [Fintype N] [Fintype H]
    (x y : N → ℝ) (u v : H → ℝ) :
    Sum.elim x u ⬝ᵥ Sum.elim y v = x ⬝ᵥ y + u ⬝ᵥ v := by
  exact Fintype.sum_sum_type _

section Construction

variable {G L : Type*} [Fintype G] [Fintype L] [DecidableEq G] [DecidableEq L]

def c (G : Type*) [Fintype G] := 2 * (Fintype.card G : ℝ) - 1

omit [DecidableEq G] in
lemma c_pos (o : G) : 0 < c G := by
  have h : (1:ℝ) ≤ Fintype.card G := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨o⟩
  unfold c
  linarith

/-- Group o keeps the members in s. Its second block uses a scaled
simplex of size |s|. Every other group uses only the first block. -/
def rows (o : G) (s : Finset L) (d : L) (p : G × L) :
    (↥(Finset.univ.erase o) ⊕ ↥(s.erase d)) → ℝ :=
  Sum.elim (point 2 (tag Finset.univ o p.1))
    (if p.1=o then Real.sqrt (c G) • point 1 (tag s d p.2) else 0)

omit [Fintype L] in
theorem rows_gram (o : G) (s : Finset L) (d : L) (hd : d ∈ s)
    (p q : G × L) (hp : p.1 = o → p.2 ∈ s) (hq : q.1 = o → q.2 ∈ s) :
    rows o s d p ⬝ᵥ rows o s d q =
      (if p.1=q.1 then c G else 0) - 2 +
      (if p.1=o ∧ q.1=o ∧ p.2=q.2 then (s.card:ℝ)*c G else 0) := by
  have hdim : 1+2*((Finset.univ : Finset G).card-1:ℝ) = c G := by
    rw [Finset.card_univ, c]
    ring
  rw [rows, rows, dot_blocks,
    tag_gram (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ o) 2 (by norm_num),
    hdim]
  by_cases hpo : p.1=o
  · by_cases hqo : q.1=o
    · have hs := Real.sq_sqrt (c_pos o).le
      rw [if_pos hpo, if_pos hpo, if_pos hqo, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, ← mul_assoc, ← sq, hs, tag_gram (hp hpo) (hq hqo) hd 1 (by norm_num)]
      by_cases he : p.2=q.2
      · simp only [hpo,hqo,he,if_true,and_self,ite_self]
        ring
      simp only [hpo,hqo,he,if_true,if_false,and_false]
      ring
    simp [hpo, hqo, Ne.symm hqo]
  simp [hpo]

/-- The prescribed off-diagonal pairing. -/
def required (p q : G × L) : ℝ := if p.1=q.1 then 2*(Fintype.card G : ℝ)-3 else -2

/-- A single observation variance works in every restriction. -/
def variance (G L : Type*) [Fintype G] [Fintype L] : ℝ :=
  (2*(Fintype.card G : ℝ)-3) + Fintype.card L * (2*(Fintype.card G : ℝ)-1) + 1

/-- The strict inequality leaves positive variance for independent noise. -/
def Fits (P : G × L → Prop) {m : ℕ} (u : G × L → Fin m → ℝ) : Prop :=
  (∀ p, P p → u p ⬝ᵥ u p < variance G L) ∧
  ∀ p, P p → ∀ q, P q → p ≠ q → u p ⬝ᵥ u q = required p q

/-- A representation with |G|+|s|-2 factors when the distinguished
group has |s| members and every other group is full. -/
theorem partial_fit (o : G) (s : Finset L) (hs : s.Nonempty) :
    ∃ u : G × L → Fin (Fintype.card G + s.card - 2) → ℝ,
      Fits (fun p => p.1=o → p.2 ∈ s) u := by
  obtain ⟨d,hd⟩ := hs
  let K := ↥(Finset.univ.erase o) ⊕ ↥(s.erase d)
  have hdim : Fintype.card K = Fintype.card G + s.card - 2 := by
    unfold K
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
      Finset.card_erase_of_mem hd, Finset.card_erase_of_mem (Finset.mem_univ o),
      Finset.card_univ]
    have := Fintype.card_pos_iff.mpr ⟨o⟩
    have := Finset.card_pos.mpr ⟨d,hd⟩
    omega
  let e := (Fintype.equivFinOfCardEq hdim).symm
  let u (p : G × L) := rows o s d p ∘ e
  have dot (p q : G × L) : u p ⬝ᵥ u q = rows o s d p ⬝ᵥ rows o s d q :=
    e.sum_comp (fun k => rows o s d p k * rows o s d q k)
  refine ⟨u,?_,?_⟩
  · intro p hp
    rw [dot, rows_gram o s d hd _ _ hp hp, if_pos rfl]
    have hle : (s.card:ℝ) ≤ Fintype.card L := by
      exact_mod_cast Finset.card_le_univ s
    have hpos := (c_pos o).le
    have hmul := mul_le_mul_of_nonneg_right hle hpos
    have hfull := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card L)) hpos
    by_cases h : p.1=o
    · rw [if_pos ⟨h,h,rfl⟩]
      unfold c at *
      unfold variance
      linarith
    rw [if_neg (fun h' => h h'.1)]
    unfold c at *
    unfold variance
    linarith
  · intro p hp q hq hne
    have hx : ¬(p.1=o ∧ q.1=o ∧ p.2=q.2) := by
      rintro ⟨h,h',he⟩
      exact hne (Prod.ext (h.trans h'.symm) he)
    rw [dot, rows_gram o s d hd _ _ hp hq, if_neg hx, add_zero, required, c]
    split <;> ring

/-- The full example has a strictly positive diagonal noise term and
therefore gives a positive definite covariance matrix. -/
theorem full_fit (o : G) (d : L) :
    ∃ u : G × L → Fin (Fintype.card G + Fintype.card L - 2) → ℝ,
      Fits (fun _ => True) u := by
  have h := partial_fit o Finset.univ ⟨d,Finset.mem_univ d⟩
  simpa only [Finset.card_univ, Finset.mem_univ, implies_true] using h

/-- Delete any one position. Every other member of its group and all
the other groups have a representation with one fewer factor. -/
theorem deletion_fit (p : G × L) (hl : 2 ≤ Fintype.card L) :
    ∃ u : G × L → Fin (Fintype.card G + Fintype.card L - 3) → ℝ,
      Fits (fun q => q ≠ p) u := by
  let s := Finset.univ.erase p.2
  have hcard : s.card = Fintype.card L - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ p.2), Finset.card_univ]
  have hs : s.Nonempty := Finset.card_pos.mp (by omega)
  have hdim : Fintype.card G + s.card - 2 = Fintype.card G + Fintype.card L - 3 := by
    omega
  have h := partial_fit p.1 s hs
  rw [hdim] at h
  obtain ⟨u, hu₁, hu₂⟩ := h
  have keep (q : G × L) (hne : q ≠ p) (he : q.1=p.1) : q.2 ∈ s :=
    Finset.mem_erase.mpr ⟨fun e => hne (Prod.ext he e), Finset.mem_univ _⟩
  exact ⟨u,fun q hq => hu₁ q (keep q hq),fun q hq r hr =>
    hu₂ q (keep q hq) r (keep r hr)⟩

end Construction
end FactorLower16
