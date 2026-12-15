import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Fixed histories in "How much weight survives?", Lemma 2.1.
Each of the two lists contains only the failures of its own kind,
in reverse order. No estimate conditional on the other list is needed.
A one-step hypothesis bounds the mass on the intersection of the previous
events of that kind. This follows, for instance, from the trial bound for
each atom of the corresponding past by adding over those atoms.
-/

namespace Histories16
variable {Ω : Type*} [Fintype Ω]

noncomputable def mass (p : Ω → ℝ) (s : Set Ω) : ℝ := by
  classical
  exact ∑ x, if x ∈ s then p x else 0

lemma mass_many (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (T : Set Ω) {ι : Type*} [Fintype ι] (A : ι → Set Ω)
    (cover : ∀ x ∈ T, ∃ i, x ∈ A i) :
    mass p T ≤ ∑ i, mass p (A i) := by
  classical
  unfold mass
  rw [Finset.sum_comm (s := Finset.univ (α := ι))]
  apply Finset.sum_le_sum
  intro x _
  have pos : ∀ i ∈ Finset.univ, 0 ≤ if x ∈ A i then p x else 0 := by
    intro i _
    split <;> simp [hp x]
  split
  · next hx =>
      obtain ⟨i, hi⟩ := cover x hx
      have h := Finset.single_le_sum pos (Finset.mem_univ i)
      simpa [hi] using h
  · exact Finset.sum_nonneg pos

def joint : List (Set Ω) → Set Ω
  | [] => Set.univ
  | e :: es => e ∩ joint es

def steps (p : Ω → ℝ) (q : ℝ) : List (Set Ω) → Prop
  | [] => True
  | e :: es => steps p q es ∧ mass p (e ∩ joint es) ≤ q * mass p (joint es)

lemma multiply (p : Ω → ℝ) (h1 : ∑ x, p x = 1) (q : ℝ) (hq : 0 ≤ q)
    (L : List (Set Ω)) (h : steps p q L) :
    mass p (joint L) ≤ q ^ L.length := by
  induction L with
  | nil => simp [joint, mass, h1]
  | cons e es ih =>
      obtain ⟨ht, hb⟩ := h
      rw [joint, List.length_cons, pow_succ']
      exact hb.trans (mul_le_mul_of_nonneg_left (ih ht) hq)

/-- If each rejection has one of the two causes, pick the more frequent
cause *after fixing the history*. The choice can vary from path to path. -/
theorem two_pasts {I : Type*} [Fintype I] (H : ℕ)
    (card : Fintype.card I ≤ 3 ^ (2*H))
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (T : Set Ω) (A B : I → List (Set Ω))
    (fail : ∀ x ∈ T, ∃ i, x ∈ joint (A i) ∧ x ∈ joint (B i))
    (many : ∀ i, H ≤ (A i).length + (B i).length)
    (left : ∀ i, steps p ((1/2 : ℝ)^26) (A i))
    (right : ∀ i, steps p ((1/2 : ℝ)^26) (B i)) :
    mass p T ≤ (1/2 : ℝ)^(8*H) := by
  let L := fun i => if (A i).length ≤ (B i).length then B i else A i
  have cover : ∀ x ∈ T, ∃ i, x ∈ joint (L i) := by
    intro x hx
    obtain ⟨i, a, b⟩ := fail x hx
    exact ⟨i, by unfold L; split <;> assumption⟩
  have bound (i : I) : mass p (joint (L i)) ≤ ((1/2 : ℝ)^13)^H := by
    have hn := many i
    have hl : H ≤ 2 * (L i).length := by unfold L; split <;> omega
    have ok : steps p ((1/2 : ℝ)^26) (L i) := by
      unfold L
      split
      · exact right i
      · exact left i
    apply (multiply p h1 _ (by norm_num) _ ok).trans
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc
    _ ≤ ∑ i, mass p (joint (L i)) := mass_many p hp T _ cover
    _ ≤ ∑ _i : I, ((1/2 : ℝ)^13)^H := Finset.sum_le_sum fun i _ => bound i
    _ = (Fintype.card I : ℝ) * ((1/2 : ℝ)^13)^H := by simp
    _ ≤ (3:ℝ)^(2*H) * ((1/2 : ℝ)^13)^H :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card)
        (pow_nonneg (by norm_num) _)
    _ ≤ _ := by
      rw [pow_mul, ← mul_pow, pow_mul _ 8 H]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

end Histories16
