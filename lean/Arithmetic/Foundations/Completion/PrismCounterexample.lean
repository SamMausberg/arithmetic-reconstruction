import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
/-!
# A three-core with no typical completion rank above two

We use three independent real observations in each row of the hexagonal
prism. The bottom of this file states the three-core conjecture for an
arbitrary finite bipartite graph and refutes it. The only topological
step uses the identity theorem for real analytic functions.
-/
namespace PrismCounterexample
open Set Matrix
abbrev Table := Fin 6 → Fin 3 → ℝ
/-- The observed columns, in order within each row. -/
def col : Fin 6 → Fin 3 → Fin 6 :=
  ![![0,2,3], ![0,1,4], ![1,2,5], ![0,3,4], ![1,4,5], ![2,3,5]]

theorem rows_distinct : ∀ i, Function.Injective (col i) := by
  unfold Function.Injective
  decide

theorem three_in_each_column :
    ∀ j : Fin 6, (Finset.univ.filter fun i ↦ ∃ s, col i s = j).card = 3 := by
  decide

/-- A product of denominators after clearing fractions. The third
observation in the first row is used only at the last step. -/
def disc (a b d e f g h i j k l m n o p q r : ℝ) : ℝ :=
  let A := e - d*m
  let B := f - d*n
  let C := b*g - a*h*m
  let D := b*i - a*h*o
  let E := l - j*n
  let F := b*r - a*p*o
  a*b*A*B*C*D*(j*F*C*B-a*p*E*A*D)*(j*b*q-a*p*k)
def guard (v : Table) : ℝ :=
  disc (v 0 0) (v 0 1) (v 1 0) (v 1 1) (v 1 2) (v 2 0) (v 2 1) (v 2 2)
    (v 3 0) (v 3 1) (v 3 2) (v 4 0) (v 4 1) (v 4 2) (v 5 0) (v 5 1) (v 5 2)
def seed : Table := ![![1,1,0],![0,1,1],![1,0,1],![1,0,0],![0,0,0],![0,1,1]]
lemma guard_seed : guard seed = 1 := by
  change disc 1 1 0 1 1 1 0 1 1 0 0 0 0 0 0 1 1 = 1
  norm_num [disc]

lemma coordinate_analytic (v : Table) (i : Fin 6) (j : Fin 3) :
    AnalyticAt ℝ (fun w : Table ↦ w i j) v := by
  let π : Table →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.proj i
  let ρ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  exact (ρ.comp π).analyticAt v

lemma mul_analytic {v : Table} {f g : Table → ℝ}
    (h : AnalyticAt ℝ f v) (k : AnalyticAt ℝ g v) :
    AnalyticAt ℝ (fun x ↦ f x * g x) v := h.mul k
lemma sub_analytic {v : Table} {f g : Table → ℝ}
    (h : AnalyticAt ℝ f v) (k : AnalyticAt ℝ g v) :
    AnalyticAt ℝ (fun x ↦ f x - g x) v := h.sub k

/-- The exceptional set is cut out by an analytic function. -/
lemma guard_analytic : AnalyticOnNhd ℝ guard univ := by
  intro v _
  unfold guard disc
  dsimp only
  repeat' first | apply mul_analytic | apply sub_analytic | apply coordinate_analytic

theorem guard_in_open (U : Set Table) (hu : IsOpen U) (hne : U.Nonempty) :
    ∃ v ∈ U, guard v ≠ 0 := by
  by_contra! h
  obtain ⟨v,hv⟩ := hne
  have heq : guard = fun _ ↦ 0 :=
    guard_analytic.eq_of_eventuallyEq analyticOnNhd_const
      ((hu.eventually_mem hv).mono (fun x hx ↦ h x hx))
  have hh := congrFun heq seed
  rw [guard_seed] at hh
  exact one_ne_zero hh

/-- Recover the column shared by rows three and five. Its second
coordinate must be nonzero to put back row zero. -/
lemma solve (j S W V k F : ℝ) (h : j*V-W*S ≠ 0) (h' : j*F-W*k ≠ 0) :
    ∃ X Y, Y ≠ 0 ∧ j*X+S*Y = k ∧ W*X+V*Y = F := by
  refine ⟨(k*V-F*S)/(j*V-W*S), (j*F-W*k)/(j*V-W*S), div_ne_zero h' h, ?_, ?_⟩
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff h]
    ring
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff h]
    ring

set_option maxHeartbeats 1200000 in
theorem construct (a b c d e f g h i j k l m n o p q r : ℝ)
    (ok : disc a b d e f g h i j k l m n o p q r ≠ 0) :
    ∃ M : Matrix (Fin 6) (Fin 6) ℝ, M.rank ≤ 2 ∧
        M 0 0 = a ∧ M 0 2 = b ∧ M 0 3 = c ∧
        M 1 0 = d ∧ M 1 1 = e ∧ M 1 4 = f ∧
        M 2 1 = g ∧ M 2 2 = h ∧ M 2 5 = i ∧
        M 3 0 = j ∧ M 3 3 = k ∧ M 3 4 = l ∧
        M 4 1 = m ∧ M 4 4 = n ∧ M 4 5 = o ∧
        M 5 2 = p ∧ M 5 3 = q ∧ M 5 5 = r := by
  let A := e - d*m
  let B := f - d*n
  let C := b*g - a*h*m
  let D := b*i - a*h*o
  let E := l - j*n
  let F := b*r - a*p*o
  change a*b*A*B*C*D*(j*F*C*B-a*p*E*A*D)*(j*b*q-a*p*k) ≠ 0 at ok
  simp only [mul_ne_zero_iff] at ok
  rcases ok with ⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hA⟩,hB⟩,hC⟩,hD⟩,det⟩,minor⟩
  let S := E*A/B
  let V := F*C/D
  have hs : j*V-a*p*S ≠ 0 := by
    intro he
    apply det
    unfold V S at he
    field_simp at he
    linear_combination he
  have hm : j*(b*q)-a*p*k ≠ 0 := by rwa [← mul_assoc]
  obtain ⟨X,Y,hy,h₁,h₂⟩ := solve j S (a*p) V k (b*q) hs hm
  -- Columns zero and two of W are proportional. Row zero is then
  -- determined by its first and third observations.
  let U : Matrix (Fin 6) (Fin 2) ℝ := Matrix.of
    ![![a,(c-a*X)/Y], ![d,A], ![a*h/b,C/b], ![j,S], ![1,0], ![a*p/b,V/b]]
  let W : Matrix (Fin 2) (Fin 6) ℝ := Matrix.of
    ![![1,m,b/a,X,n,o], ![0,1,0,Y,B/A,D/C]]
  have rank_bound : (U*W).rank ≤ 2 :=
    (Matrix.rank_mul_le_left _ _).trans (by simpa using U.rank_le_card_width)
  refine ⟨U*W, rank_bound, ?_⟩
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  change a*1+((c-a*X)/Y)*0 = a ∧ a*(b/a)+((c-a*X)/Y)*0 = b ∧ a*X+((c-a*X)/Y)*Y = c ∧
        d*1+A*0 = d ∧ d*m+A*1 = e ∧ d*n+A*(B/A) = f ∧
        (a*h/b)*m+(C/b)*1 = g ∧ (a*h/b)*(b/a)+(C/b)*0 = h ∧ (a*h/b)*o+(C/b)*(D/C) = i ∧
        j*1+S*0 = j ∧ j*X+S*Y = k ∧ j*n+S*(B/A) = l ∧
        1*m+0*1 = m ∧ 1*n+0*(B/A) = n ∧ 1*o+0*(D/C) = o ∧
        (a*p/b)*(b/a)+(V/b)*0 = p ∧ (a*p/b)*X+(V/b)*Y = q ∧ (a*p/b)*o+(V/b)*(D/C) = r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ring
  · field_simp; ring
  · field_simp; ring
  · ring
  · unfold A; ring
  · field_simp; unfold B; ring
  · field_simp; unfold C; ring
  · field_simp; ring
  · field_simp; unfold D; ring
  · ring
  · exact h₁
  · unfold S; field_simp; unfold E; ring
  · ring
  · ring
  · ring
  · field_simp; ring
  · field_simp; rw [h₂, mul_comm b q]
  · unfold V; field_simp; unfold F; ring

def Matches (v : Table) (M : Matrix (Fin 6) (Fin 6) ℝ) : Prop :=
  ∀ i s, M i (col i s) = v i s

theorem dense_completion (U : Set Table) (hu : IsOpen U) (hne : U.Nonempty) :
    ∃ v ∈ U, ∃ M : Matrix (Fin 6) (Fin 6) ℝ, M.rank ≤ 2 ∧ Matches v M := by
  obtain ⟨v,hv,h⟩ := guard_in_open U hu hne
  obtain ⟨M,hM,ma, mb, mc, md, me, mf, mg, mh, mi, mj, mk, ml, mm, mn, mo, mp, mq, mr⟩ := construct
    (v 0 0) (v 0 1) (v 0 2)
    (v 1 0) (v 1 1) (v 1 2)
    (v 2 0) (v 2 1) (v 2 2)
    (v 3 0) (v 3 1) (v 3 2)
    (v 4 0) (v 4 1) (v 4 2)
    (v 5 0) (v 5 1) (v 5 2) h
  refine ⟨v,hv,M,hM,?_⟩
  intro i s
  fin_cases i <;> fin_cases s <;> assumption

/-! ## Comparison with the conjecture

Enumerating the observed columns separately in each row gives a table
with exactly one real coordinate per edge. The core hypothesis asks
for an induced nonempty subgraph with minimum degree at least three.
-/

variable {rows columns : ℕ} {width : Fin rows → ℕ}
abbrev Pattern (width : Fin rows → ℕ) (columns : ℕ) :=
  (i : Fin rows) → Fin (width i) → Fin columns

def HasThreeCore (G : Pattern width columns) : Prop :=
  ∃ (R : Finset (Fin rows)) (C : Finset (Fin columns)), R.Nonempty ∧ C.Nonempty ∧
    (∀ i ∈ R, 3 ≤ (Finset.univ.filter fun s ↦ G i s ∈ C).card) ∧
    (∀ j ∈ C, 3 ≤ (R.filter fun i ↦ ∃ s, G i s = j).card)

def IsTypical (G : Pattern width columns) (r : ℕ) : Prop :=
  ∃ U : Set ((i : Fin rows) → Fin (width i) → ℝ), IsOpen U ∧ U.Nonempty ∧
    ∀ v ∈ U, (∃ M : Matrix (Fin rows) (Fin columns) ℝ,
      M.rank = r ∧ ∀ i s, M i (G i s) = v i s) ∧
    ∀ M : Matrix (Fin rows) (Fin columns) ℝ, (∀ i s, M i (G i s) = v i s) → r ≤ M.rank

/-- Conjecture 1.4 of Bernstein, Blekherman and Sinn. -/
def ThreeCoreConjecture : Prop :=
  ∀ (m n : ℕ) (w : Fin m → ℕ) (G : Pattern w n), (∀ i, Function.Injective (G i)) →
    HasThreeCore G → ∃ r, 3 ≤ r ∧ IsTypical G r

theorem prism_core : HasThreeCore (width := fun _ : Fin 6 ↦ 3) col := by
  refine ⟨Finset.univ,Finset.univ,Finset.univ_nonempty,Finset.univ_nonempty,?_,?_⟩
  · intro i _
    simp
  · intro j _
    exact (three_in_each_column j).ge

theorem not_three_core_conjecture : ¬ ThreeCoreConjecture := by
  intro conjecture
  obtain ⟨r,hr,U,hU,hn,h⟩ := conjecture 6 6 (fun _ ↦ 3) col rows_distinct prism_core
  obtain ⟨v,hv,M,hM,hm⟩ := dense_completion U hU hn
  exact (by decide : ¬ (3 : ℕ) ≤ 2) (hr.trans (((h v hv).2 M hm).trans hM))

end PrismCounterexample
