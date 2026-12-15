import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-! The selection step for definable graphs, after reduction to finitely
many tests. A point packages a tuple with its ambient module. The Boolean
rule need be fixed only within one ambient module. -/
namespace LogicalTests

variable {Point I : Type*} (test : I → Point → Prop) (graph : Point → Prop)
  (sum : Point → Point → Point)

theorem finite_witness (unit : ∃ x, graph x)
    (split : ∀ i x y, test i (sum x y) ↔ test i x ∧ test i y)
    (closed : ∀ x y, graph x → graph y → graph (sum x y))
    (F : Finset I) :
    ∃ c, graph c ∧ ∀ i ∈ F, test i c → ∀ x, graph x → test i x := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨x,h⟩ := unit
    exact ⟨x, h, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨x,hx,H⟩ := ih
    by_cases a : ∀ y, graph y → test i y
    · refine ⟨x,hx,?_⟩
      intro j hj h
      rcases Finset.mem_insert.mp hj with e | e
      · exact e.symm ▸ a
      · exact H j e h
    · simp only [not_forall] at a
      obtain ⟨y,hy,hf⟩ := a
      refine ⟨sum x y,closed x y hx hy,?_⟩
      intro j hj h
      have u := (split j x y).mp h
      rcases Finset.mem_insert.mp hj with e | e
      · subst j
        exact (hf u.2).elim
      · exact H j e u.1

theorem conjunction [Fintype I] {Index : Type*}
    (ambient : Point → Index) (zero : Point → Point)
    (inh : Nonempty Point)
    (same : ∀ x y, ambient (sum x y) = ambient (sum x (zero y)))
    (at_zero : ∀ x, graph (zero x))
    (linear : ∀ i x, test i (zero x))
    (split : ∀ i x y, test i (sum x y) ↔ test i x ∧ test i y)
    (prod : ∀ x y, graph (sum x y) ↔ graph x ∧ graph y)
    (decides : ∀ x y, ambient x = ambient y →
        (∀ i, test i x ↔ test i y) → (graph x ↔ graph y)) (x : Point) :
    graph x ↔ ∀ i, (∀ y, graph y → test i y) → test i x := by
  constructor
  · exact fun h _ q => q x h
  intro ans
  obtain ⟨z⟩ := inh
  obtain ⟨c,hc,kept⟩ := finite_witness test graph sum ⟨_,at_zero z⟩ split
    (fun v w a b => (prod v w).mpr ⟨a,b⟩) Finset.univ
  have agree (i : I) : test i (sum c x) ↔ test i (sum c (zero x)) := by
    rw [split,split]
    exact ⟨fun h => ⟨h.1,linear i x⟩,fun h =>
      ⟨h.1,ans i (kept i (Finset.mem_univ i) h.1)⟩⟩
  have ok := (decides _ _ (same c x) agree).mpr
    ((prod c (zero x)).mpr ⟨hc,at_zero x⟩)
  exact ((prod c x).mp ok).2

end LogicalTests
