import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Order.Basic

/-!
# Exact number of fixed threshold questions

Positions start at zero here (h = i+2 in ED). A row is an integer
sequence. A test asks whether the row lies below a given sequence.
The last possible change of each threshold and the examples attaining
it suffice to determine the minimum for an arbitrary class of rows.
-/

namespace Thresholds24

abbrev Row := ℕ → ℤ
def accepts (v x : Row) : Prop := ∀ i, x i ≤ v i

def separates {Q : Type*} (P : Row → Prop) (v : Q → Row) : Prop :=
  ∀ x y, P x → P y → (∀ q, accepts (v q) x ↔ accepts (v q) y) → x = y

/-- t runs over thresholds. w t counts the positions where crossing t
can matter. At j = w t the moving step disappears. -/
def ladder (w : ℤ → ℕ) (t : ℤ) (j i : ℕ) : ℤ :=
  if j < w t ∧ j ≤ i then
    if 0 ≤ t then t+1 else t
  else if 0 ≤ t then t else t+1

abbrev Questions (w : ℤ → ℕ) := (t : ℤ) × Fin (w t)

variable {P : Row → Prop} {w : ℤ → ℕ} {Q : Type*}

/-- For threshold t, knowing the first w t comparisons suffices. -/
def stops (P : Row → Prop) (w : ℤ → ℕ) : Prop :=
  ∀ x, P x → ∀ t i, w t ≤ i →
    (x i ≤ t ↔ if w t = 0 then 0 ≤ t else x (w t - 1) ≤ t)

def test (w : ℤ → ℕ) (n : ℤ) (q : Questions w) : Row :=
  fun i => if i = q.2.val then q.1 else n

theorem fixed_upper (n : ℤ) (bound : ∀ x, P x → ∀ i, x i ≤ n)
    (tail : stops P w) : separates P (test w n) := by
  intro x y hx hy agree
  have read (t : ℤ) (i : ℕ) (hi : i < w t) : x i ≤ t ↔ y i ≤ t := by
    have atOne (z : Row) (hz : P z) :
        accepts (test w n ⟨t, i, hi⟩) z ↔ z i ≤ t := by
      constructor
      · intro h
        simpa [test] using h i
      · intro h j
        by_cases e : j = i
        · simpa [test, e] using h
        · simpa [test, e] using bound z hz j
    exact (atOne x hx).symm.trans ((agree ⟨t, i, hi⟩).trans (atOne y hy))
  funext i
  have allLevels (t : ℤ) : x i ≤ t ↔ y i ≤ t := by
    by_cases hi : i < w t
    · exact read t i hi
    rw [tail x hx t i (by omega), tail y hy t i (by omega)]
    split
    · exact Iff.rfl
    · exact read t _ (by omega)
  exact le_antisymm ((allLevels (y i)).mpr le_rfl) ((allLevels (x i)).mp le_rfl)

private def cuts (v : Row) (a : Questions w) : Prop :=
  ¬ (accepts v (ladder w a.1 a.2) ↔ accepts v (ladder w a.1 (a.2.val+1)))

/-- A separating question has minimum entry exactly the threshold. -/
private theorem level {v : Row} {a : Questions w} (h : cuts v a) :
    (∀ i, a.1 ≤ v i) ∧ ∃ i, v i = a.1 := by
  have low (j i : ℕ) : a.1 ≤ ladder w a.1 j i := by
    unfold ladder
    split_ifs <;> omega
  have hv : ∀ i, a.1 ≤ v i := by
    intro i
    by_contra hn
    apply h
    exact iff_of_false (fun e => hn ((low _ i).trans (e i)))
      (fun e => hn ((low _ i).trans (e i)))
  refine ⟨hv, ?_⟩
  by_contra! hn
  have ok (j : ℕ) : accepts v (ladder w a.1 j) := by
    intro i
    have := hv i
    specialize hn i
    unfold ladder
    split_ifs <;> omega
  exact h (iff_of_true (ok _) (ok _))

private theorem ordered {v : Row} {t : ℤ} {i j : Fin (w t)}
    (hi : cuts v ⟨t, i⟩) (hj : cuts v ⟨t, j⟩) : ¬ i.val < j.val := by
  intro lt
  have mono (a b : ℕ) (hab : a ≤ b) (k : ℕ) :
      (0 ≤ t → ladder w t b k ≤ ladder w t a k) ∧
      (t < 0 → ladder w t a k ≤ ladder w t b k) := by
    unfold ladder
    split_ifs <;> omega
  by_cases e : accepts v (ladder w t (i.val+1))
  · by_cases ht : 0 ≤ t
    · apply hj
      apply iff_of_true
      · exact fun k => ((mono _ j.val lt k).1 ht).trans (e k)
      · exact fun k => ((mono _ (j.val+1) (by omega) k).1 ht).trans (e k)
    · apply hi
      exact iff_of_true (fun k => ((mono i.val _ (Nat.le_succ _) k).2 (by omega)).trans (e k)) e
  · by_cases ht : 0 ≤ t
    · apply hi
      exact iff_of_false (fun h => e fun k =>
        ((mono i.val _ (Nat.le_succ _) k).1 ht).trans (h k)) e
    · apply hj
      apply iff_of_false
      · exact fun h => e fun k => ((mono _ j.val lt k).2 (by omega)).trans (h k)
      · exact fun h => e fun k => ((mono _ (j.val+1) (by omega) k).2 (by omega)).trans (h k)

/-- Every separating list contains at least one question per entry in the
two counts of ED §7. The injection also applies to infinite lists. -/
theorem fixed_lower (examples : ∀ t, 0 < w t → ∀ j ≤ w t, P (ladder w t j))
    (v : Q → Row) (dist : separates P v) :
    ∃ f : Questions w → Q, Function.Injective f := by
  have witness (a : Questions w) : ∃ q, cuts (v q) a := by
    obtain ⟨t, i, hi⟩ := a
    by_contra! h
    have e := dist _ _ (examples t (by omega) i hi.le)
      (examples t (by omega) (i+1) hi) (fun q => not_not.mp (h q))
    have he := congrFun e i
    simp only [ladder] at he
    split_ifs at he <;> omega
  choose f hf using witness
  refine ⟨f, ?_⟩
  rintro ⟨t, i⟩ ⟨u, j⟩ eq
  have a := hf ⟨t, i⟩
  have b := hf ⟨u, j⟩
  rw [eq] at a
  obtain ⟨la, ia, ea⟩ := level a
  obtain ⟨lb, ib, eb⟩ := level b
  have tu : t = u := le_antisymm ((la ib).trans eb.le) ((lb ia).trans ea.le)
  subst u
  have ij : i = j := Fin.ext (le_antisymm (le_of_not_gt (ordered b a))
    (le_of_not_gt (ordered a b)))
  rw [ij]

end Thresholds24
