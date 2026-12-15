import Arithmetic.Bases.Reserves.RiverFractionDirection
/-!
# Tight sets of an integral submodular rank function
-/
noncomputable section
namespace Rota.Girth.River.Fraction
open Set Matroid
open scoped Classical

variable {α ι β : Type*} [Fintype α] [Fintype ι] [Fintype β]
    {M : Matroid α} {c : α → ι} {x y : α → ℝ} {U V F : Set α}

structure Rank (α : Type*) where
  val : Set α → ℕ
  bound : ∀ U, val U ≤ U.ncard
  submod : ∀ U V, val (U ∩ V) + val (U ∪ V) ≤ val U + val V

def Tight (r : Rank α) (x : α → ℝ) (U : Set α) := mass x U = r.val U

structure Fits (r : Rank α) (x : α → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ x e
  cap : ∀ U, mass x U ≤ r.val U
  total : Tight r x univ

variable {r s : Rank α}

lemma Tight.whole (h : Tight r x U) : whole x U :=
  ⟨(r.val U : ℤ),by rw [Int.cast_natCast]; exact h⟩

lemma Fits.upper (h : Fits r x) (e : α) : x e ≤ 1 := by
  have hle : r.val {e} ≤ 1 := by simpa using r.bound {e}
  simpa using (h.cap {e}).trans (show (r.val {e} : ℝ) ≤ 1 by exact_mod_cast hle)

lemma tight_empty (r : Rank α) (x : α → ℝ) : Tight r x ∅ := by
  have h : r.val ∅ = 0 := by simpa using r.bound ∅
  simp [Tight,h]

lemma Fits.closed (h : Fits r x) (hu : Tight r x U) (hv : Tight r x V) :
    Tight r x (U ∩ V) ∧ Tight r x (U ∪ V) := by
  have hs : (r.val (U ∩ V) : ℝ) + r.val (U ∪ V) ≤ (r.val U : ℝ) + r.val V := by
    exact_mod_cast r.submod U V
  unfold Tight at *
  constructor <;> linarith only [h.cap (U ∩ V),h.cap (U ∪ V),hu,hv,hs,mass_eq x U V]

lemma Fits.closure (h : Fits r x) (A : Set (Set α)) (ha : ∀ U ∈ A, Tight r x U) :
    Tight r x (⋂₀ A) ∧ Tight r x (⋃₀ A) := by
  induction A, toFinite A using Set.Finite.induction_on with
  | empty => simpa using And.intro h.total (tight_empty r x)
  | @insert U A _ _ ih =>
    have hh := ih (fun V hV ↦ ha V (mem_insert_of_mem _ hV))
    have hu := ha U (mem_insert U _)
    rw [sInter_insert,sUnion_insert]
    exact ⟨(h.closed hu hh.1).1,(h.closed hu hh.2).2⟩

def signature (r : Rank α) (x : α → ℝ) (e : α) := {U : Set α | Tight r x U ∧ e ∈ U}

lemma Fits.cell (h : Fits r x) (e : α) : whole x (fiber (signature r x) (signature r x e)) := by
  let A := signature r x e
  let B := {U : Set α | Tight r x U ∧ e ∉ U}
  have hA := (h.closure A (fun U hu ↦ hu.1)).1
  have hB := (h.closure B (fun U hu ↦ hu.1)).2
  have hcell : fiber (signature r x) (signature r x e) = (⋂₀ A) \ ((⋂₀ A) ∩ ⋃₀ B) := by
    ext f
    change signature r x f = signature r x e ↔ _
    constructor
    · intro he
      have hf : f ∈ ⋂₀ A := by
        apply mem_sInter.mpr
        intro U hu
        change U ∈ signature r x e at hu
        rw [← he] at hu
        exact hu.2
      refine ⟨hf,?_⟩
      intro hn
      obtain ⟨U,hU,hfU⟩ := mem_sUnion.mp hn.2
      have hu : U ∈ signature r x f := ⟨hU.1,hfU⟩
      rw [he] at hu
      exact hU.2 hu.2
    rintro ⟨hf,hn⟩
    ext U
    constructor
    · intro hu
      refine ⟨hu.1,by_contra fun he ↦ hn ⟨hf,mem_sUnion.mpr ⟨U,⟨hu.1,he⟩,hu.2⟩⟩⟩
    intro hu
    exact ⟨hu.1,mem_sInter.mp hf U hu⟩
  rw [hcell]
  exact (h.closed hA hB).1.whole.diff hA.whole inter_subset_left

lemma Fits.active_cell (h : Fits r x) :
    ∀ i ∈ signature r x '' fractional x, whole x (fiber (signature r x) i) := by
  rintro _ ⟨e,_,rfl⟩
  exact h.cell e

lemma tight_direction (h : ∀ i, mass y (fiber (signature r x) i) = 0) :
    ∀ U, Tight r x U → mass y U = 0 := by
  intro U hu
  rw [← mass_parts y (signature r x) U]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : U ∈ i
  · have he : fiber (signature r x) i ⊆ U := by
      intro e he
      change signature r x e = i at he
      rw [← he] at hi
      exact hi.2
    rw [inter_eq_self_of_subset_left he,h i]
  have he : Disjoint (fiber (signature r x) i) U := by
    apply disjoint_left.mpr
    intro e he heu
    change signature r x e = i at he
    rw [← he] at hi
    exact hi ⟨hu,heu⟩
  rw [he.inter_eq,mass_empty]

structure Direction (r s : Rank α) (x y : α → ℝ) : Prop where
  ne : y ≠ 0
  zeros : ∀ e, x e = 0 → y e = 0
  left : ∀ U, Tight r x U → mass y U = 0
  right : ∀ U, Tight s x U → mass y U = 0

lemma Fits.movable (h : Fits r x) (g : Fits s x) (hf : (fractional x).Nonempty) :
    ∃ y, Direction r s x y := by
  obtain ⟨y,hy,h0,h1,h2⟩ := direction _ _ hf h.active_cell g.active_cell
  exact ⟨y,hy,fun e he ↦ h0 e (fun h ↦ h ⟨0,by simpa using he⟩),
    tight_direction h1,tight_direction h2⟩

end Rota.Girth.River.Fraction
