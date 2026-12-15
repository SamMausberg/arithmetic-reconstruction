import Arithmetic.Rank.Fittings.UpperTests
import Arithmetic.Rank.Fittings.GraphMatrix

/-!
For a linear model with the three correction identities, construct a fitting
of the same graph that appears in the matrix lower bound.
-/

namespace RankGap.Graph922.Model

open RankGap Vertex Letter Module

noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (M : Model K V)

def vertices : Node → Vertex K V (World K V)
  | .w a => anchor K V a
  | .arm (k,b,h) => ((M.big (side k) (letter k)).slotAt (.inr b)).takeHalf h
  | .fine (f,h,b) => (M.small f h).slotAt (.inr b)
  | .test (t,h) => (M.testAt t).takeHalf h

theorem arm_contains (k : Key) (l : Slot) (h : Bool) :
    ((M.big (side k) (letter k)).slotAt l).contains (M.vertices (ord k l h)) := by
  rcases l with i|b
  · exact M.big_anchors _ _ i h
  · exact takes _ h

theorem fine_contains (f h : Bool) (l : Slot) :
    ((M.small f h).slotAt l).contains (M.vertices (tiny f h l)) := by
  rcases l with i|b
  · exact M.small_anchors f h i
  · exact contains_self _

theorem twin (k : Key) (l : Slot) :
    (M.vertices (ord k l false)).zeroPair (M.vertices (ord k l true)) := by
  rcases l with i|b
  · exact halves (plane K V (axisAt (side k) i))
  · exact halves _

theorem selectorX (t : Case) (h : Bool) :
    (M.testAt t).zeroPair (M.vertices (selX (triple t).1 h)) := by
  have s : side (keyX (triple t).1) = .x := by cases t <;> rfl
  have l : letter (keyX (triple t).1) = (triple t).1 := by cases t <;> rfl
  unfold selX
  rw [vertices, s, l]
  exact (M.testX t).restrict (contains_self _) (takes _ h)

theorem selectorZ (t : Case) (h : Bool) :
    (M.testAt t).zeroPair (M.vertices (selZ (triple t).2.2 h)) := by
  have s : side (keyZ (triple t).2.2) = .z := by cases t <;> rfl
  have l : letter (keyZ (triple t).2.2) = (triple t).2.2 := by cases t <;> rfl
  unfold selZ
  rw [vertices, s, l]
  exact (M.testZ t).restrict (contains_self _) (takes _ h)

theorem selectorY (t : Case) (h : Bool) :
    (M.testAt t).zeroPair (M.vertices (selY (triple t).2.1 h)) := by
  by_cases r : (triple t).2.1 = ref
  · rw [r]
    exact M.testFine t false h r
  by_cases q : (triple t).2.1 = R
  · rw [q]
    exact M.testFine t true h q
  have s : side (keyY (triple t).2.1) = .y := by cases t <;> rfl
  have l : letter (keyY (triple t).2.1) = (triple t).2.1 := by
    cases t <;> first | rfl | exact (r rfl).elim | exact (q rfl).elim
  have e : selY (triple t).2.1 h = .arm (keyY (triple t).2.1,.u,h) := by
    cases t <;> first | rfl | exact (r rfl).elim | exact (q rfl).elim
  rw [e, vertices, s, l]
  exact (M.testY t).restrict (contains_self _) (takes _ h)

theorem fits : Fitting M.vertices := by
  intro r on'
  change (M.vertices r.ends.1).zeroPair (M.vertices r.ends.2)
  cases r with
  | anchors a =>
    obtain ⟨i,j⟩ := a
    exact anchors_zero K V i j (of_decide_eq_true on')
  | twin a =>
    obtain ⟨k,l⟩ := a
    exact M.twin k l
  | inside a =>
    obtain ⟨k,l,m,h,g⟩ := a
    exact (Chart.slot_zero _ (l := l) (m := m) on').restrict
      (M.arm_contains k l h) (M.arm_contains k m g)
  | outside a =>
    obtain ⟨k,l,h,g⟩ := a
    exact (M.big_out (side k) (letter k) l).restrict (M.arm_contains k l h) (takes _ g)
  | small a =>
    obtain ⟨f,h,l,m⟩ := a
    exact (Chart.slot_zero _ (l := l) (m := m) on').restrict
      (M.fine_contains f h l) (M.fine_contains f h m)
  | smallOut a =>
    obtain ⟨f,h,l,j⟩ := a
    exact (M.small_out f h l j).restrict (M.fine_contains f h l) (contains_self _)
  | testTwin t => exact halves _
  | aux a =>
    obtain ⟨t,h,g⟩ := a
    exact (M.test_aux t).restrict (takes _ h) (takes _ g)
  | x a =>
    obtain ⟨t,h,g⟩ := a
    exact (M.selectorX t g).restrict (takes _ h) (contains_self _)
  | y a =>
    obtain ⟨t,h,g⟩ := a
    exact (M.selectorY t g).restrict (takes _ h) (contains_self _)
  | z a =>
    obtain ⟨t,h,g⟩ := a
    exact (M.selectorZ t g).restrict (takes _ h) (contains_self _)

include M in
theorem upper [FiniteDimensional K V] {N : ℕ} (d : finrank K V = N) :
    ∃ A : BlockMatrix K N, Represents A ∧ A.rank ≤ 8 * N + 1 := by
  have dim : finrank K (World K V) = 8 * N + 1 := by
    simp [World, finrank_prod, finrank_pi_fintype, Four, d]
    omega
  rw [← dim]
  exact upper_from_factors M.vertices M.fits d

end
end RankGap.Graph922.Model
