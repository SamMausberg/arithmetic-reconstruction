import Arithmetic.Bases.Exceptional.RotaTwoRowsMarks

/-!
# Coloring the parallel classes at each slot

Two independent pairs can be separated simultaneously by a bipartition of
the parallel classes. Pairs of opposite colors are independent.
-/
open Finset Rota.Binary
open scoped Classical

noncomputable section
namespace Rota.TwoRows

variable {ι α : Type*} [DecidableEq α] {B C E : Finset α} {P : Rank α} {Q : ι → Rank α}
variable {x y z u v : α}

/-- Parallelism, used only on a set of nonloops. -/
def Par (P : Rank α) (x y : α) : Prop := P {x,y} ≤ 1

theorem Par.symm (h : Par P x y) : Par P y x := by
  rw [Par, pair_comm]
  exact h

theorem Par.spans (h : Par P x y) (hp : Projection P E) (hx : x ∈ E) :
    P.Spans {x} {y} := by
  rw [Rank.Spans, singleton_union]
  exact le_antisymm (h.trans (hp.single x hx).ge)
    (P.mono (singleton_subset_iff.mpr (mem_insert_self _ _)))

theorem Par.trans (h : Par P x y) (h' : Par P y z) (hp : Projection P E)
    (hx : x ∈ E) (hy : y ∈ E) : Par P x z := by
  have hs := ((h.spans hp hx).trans (h'.spans hp hy)).eq
  rw [singleton_union, hp.single _ hx] at hs
  exact hs.le

/-- The coloring never separates parallel elements. -/
def Separates (P : Rank α) (E : Finset α) (c : α → Bool) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, c x ≠ c y → 2 ≤ P {x,y}

theorem Projection.color_aligned (hp : Projection P E) (hx : x ∈ E) (hu : u ∈ E)
    (hxy : ¬ Par P x y) (huv : ¬ Par P u v) (hxv : ¬ Par P x v) (huy : ¬ Par P u y) :
    ∃ c, Separates P E c ∧ c x ≠ c y ∧ c u ≠ c v := by
  let c := fun z ↦ if Par P x z ∨ Par P u z then true else false
  have he {a b : α} (ha : a ∈ E) (hb : b ∈ E) (hab : Par P a b) :
      c a = c b := by
    have iff : Par P x a ∨ Par P u a ↔ Par P x b ∨ Par P u b :=
      ⟨fun h ↦ h.imp (fun h ↦ h.trans hab hp hx ha) (fun h ↦ h.trans hab hp hu ha),
        fun h ↦ h.imp (fun h ↦ h.trans hab.symm hp hx hb) (fun h ↦ h.trans hab.symm hp hu hb)⟩
    simp only [c, iff]
  have hxx : Par P x x := by simp [Par, hp.single _ hx]
  have huu : Par P u u := by simp [Par, hp.single _ hu]
  refine ⟨c, fun a ha b hb hn ↦ ?_, by simp [c, hxx, hxy, huy], by simp [c, huu, hxv, huv]⟩
  have hh : ¬ Par P a b := fun h ↦ hn (he ha hb h)
  unfold Par at hh
  omega

theorem Projection.color (hp : Projection P E)
    (hx : x ∈ E) (hy : y ∈ E) (hu : u ∈ E) (hv : v ∈ E)
    (hxy : 2 ≤ P {x,y}) (huv : 2 ≤ P {u,v}) :
    ∃ c, Separates P E c ∧ c x ≠ c y ∧ c u ≠ c v := by
  have hxy' : ¬ Par P x y := by unfold Par; omega
  have huv' : ¬ Par P u v := by unfold Par; omega
  by_cases halign : ¬ Par P x v ∧ ¬ Par P u y
  · exact hp.color_aligned hx hu hxy' huv' halign.1 halign.2
  have hx' : ¬ Par P x u := fun h ↦ halign
    ⟨fun h' ↦ huv' (h.symm.trans h' hp hu hx), fun h' ↦ hxy' (h.trans h' hp hx hu)⟩
  have hy' : ¬ Par P v y := fun h ↦ halign
    ⟨fun h' ↦ hxy' (h'.trans h hp hx hv), fun h' ↦ huv' (h'.trans h.symm hp hu hy)⟩
  obtain ⟨c, hc, h1, h2⟩ := hp.color_aligned hx hv hxy' (fun h ↦ huv' h.symm) hx' hy'
  exact ⟨c, hc, h1, Ne.symm h2⟩

/-- The second row uses the opposite labels for its two sides. -/
def reverse (c : ι → α → Bool) : ι → α → Bool := fun i x ↦ !(c i x)

omit [DecidableEq α] in
@[simp] theorem reverse_apply (c : ι → α → Bool) (i : ι) (x : α) :
    reverse c i x = !(c i x) := rfl

variable {a b d e : ι → Side α} {f g : Side α → ι}

/-- One simultaneous crossing coloring at every slot. -/
theorem Marks.color (hb : Marks Q B f a b) (hc : Marks Q C g d e)
    (hp : ∀ i, Projection (Q i) (B ∪ C)) :
    ∃ c : ι → α → Bool, (∀ i, Separates (Q i) (B ∪ C) (c i)) ∧
      (∀ i, c i (a i).1 ≠ c i (b i).1) ∧
      (∀ i, reverse c i (d i).1 ≠ reverse c i (e i).1) := by
  choose c hs hb' hc' using fun i ↦ (hp i).color
    (mem_union.mpr (.inl (hb.left i).1)) (mem_union.mpr (.inl (hb.right i).1))
    (mem_union.mpr (.inr (hc.left i).1)) (mem_union.mpr (.inr (hc.right i).1))
    (hb.edge i) (hc.edge i)
  exact ⟨c, hs, hb', fun i ↦ by simpa using hc' i⟩

end Rota.TwoRows
