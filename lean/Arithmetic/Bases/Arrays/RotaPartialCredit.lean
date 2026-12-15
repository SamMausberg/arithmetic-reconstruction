import Arithmetic.Bases.Packing.MatroidPaths
import Arithmetic.Bases.Arrays.RotaExchange
import Mathlib.Data.Fintype.Sum

/-!
# A rank budget when only designated labels need distinct row names

Use one common colour per original row on T. Every label outside T has
its own colour. Each step involving a designated label into column j
adds that label to the span of the marked entries there. The increase
in rank on the intersection of this span with T pays for the step.
-/
noncomputable section
open scoped Classical
namespace Rota.Partial
open Matroid Finset Path

variable {α ι : Type*} {M : Matroid α} {T : Set α} {c b : α → ι}
    {f x : α} {R S : Finset α} {j : ι}

def tag (T : Set α) (c : α → ι) (x : α) : ι ⊕ α :=
  if x ∈ T then .inl (c x) else .inr x

def name (b : α → ι) (x : α) : ι ⊕ α := .inl (b x)

@[simp] lemma name_eq {i : ι} : name b x = .inl i ↔ b x = i := by simp [name]

@[simp] lemma fiber_name : fiber (name b) (.inl j) = fiber b j := by
  ext
  simp [fiber]

@[simp] lemma short_name : shortCol (name b) f (.inl j) = shortCol b f j := by
  ext
  simp [shortCol]

@[simp] lemma step_name {y : α} :
    circuitStep M (name b) f x y ↔ circuitStep M b f x y := by
  unfold circuitStep
  simp only [show name b y = .inl (b y) from rfl,short_name]

@[simp] lemma end_name : circuitEnd M (name b) f x ↔ circuitEnd M b f x := by
  unfold circuitEnd
  simp only [show name b f = .inl (b f) from rfl,short_name]

@[simp] lemma tag_left {i : ι} : tag T c x = .inl i ↔ x ∈ T ∧ c x = i := by
  by_cases h : x ∈ T <;> simp [tag,h]

@[simp] lemma tag_right {y : α} : tag T c x = .inr y ↔ x ∉ T ∧ x = y := by
  by_cases h : x ∈ T <;> simp [tag,h]

def paid (V : Finset (ι ⊕ α)) := V.filter (fun p ↦ p.isLeft)

@[simp] lemma mem_paid {V : Finset (ι ⊕ α)} {i : ι} :
    Sum.inl i ∈ paid V ↔ Sum.inl i ∈ V := by simp [paid]

variable [DecidableEq α] [DecidableEq ι]
    {P U : ι ⊕ α → Finset (ι ⊕ α)}

def trace (M : Matroid α) (T : Set α) (b : α → ι) (f : α) (R : Finset α) (j : ι) :=
  T ∩ M.closure (col b f R j : Set α)

def Credit (M : Matroid α) (T : Set α) (b : α → ι) (f : α) (R : Finset α)
    (U : ι ⊕ α → Finset (ι ⊕ α)) : Prop :=
  ∀ j : ι, ((paid (U (.inl j))).card : ℕ∞) ≤ M.eRk (trace M T b f R j)

lemma credit_empty (M : Matroid α) (T : Set α) (b : α → ι) (f : α) :
    Credit M T b f {f} (fun _ ↦ ∅) := by
  intro j
  simp [paid]

lemma trace_mono (M : Matroid α) (T : Set α) (b : α → ι) (f : α) {R S : Finset α}
    (h : R ⊆ S) (j : ι) : trace M T b f R j ⊆ trace M T b f S j :=
  Set.inter_subset_inter_right _ (M.closure_mono (coe_subset.mpr (filter_subset_filter _ h)))

lemma outside_trace (hx : x ∉ M.closure (col b f R j : Set α)) :
    x ∉ M.closure (trace M T b f R j) := by
  intro h
  apply hx
  rw [← M.closure_closure (col b f R j : Set α)]
  exact M.closure_mono Set.inter_subset_right h

lemma trace_lt {r : ℕ} (hr : M.eRk T ≤ r) (hx : x ∈ M.E) (ht : x ∈ T)
    (hout : x ∉ M.closure (col b f R j : Set α)) :
    M.eRk (trace M T b f R j) + 1 ≤ r := by
  rw [← Matroid.eRk_insert_eq_add_one ⟨hx,outside_trace hout⟩]
  exact (M.eRk_mono (Set.insert_subset ht Set.inter_subset_left)).trans hr

/-- The fundamental circuit was marked completely, including all other
entries that might not lie in the designated set. -/
lemma incoming_closed (hb : ∀ l, M.IsBase (fiber b l))
    (hchild : ∃ y ∉ R, y ≠ f ∧ b y = j ∧ circuitStep M b f x y)
    (hmarked : ∀ y, y ≠ f → name b y = .inl j → circuitStep M (name b) f x y → y ∈ S) :
    x ∈ M.closure (col b f S j : Set α) := by
  obtain ⟨y,_,_,hy,hs⟩ := hchild
  unfold circuitStep at hs
  rw [hy] at hs
  have hc := (shortCol_indep hb f j).fundCircuit_isCircuit hs.1 hs.2.1
  have hx := hc.mem_closure_diff_singleton_of_mem (M.mem_fundCircuit x _)
  apply M.closure_mono _ hx
  rintro z ⟨hz,hzx⟩
  have hz' : z ∈ shortCol b f j := (M.fundCircuit_subset_insert _ _ hz).resolve_left hzx
  have he : circuitStep M b f x z := by
    unfold circuitStep
    rw [hz'.2]
    exact ⟨hs.1,hs.2.1,hz⟩
  exact mem_filter.mpr ⟨hmarked z hz'.1 (name_eq.mpr hz'.2) (step_name.mpr he),hz'⟩

lemma Credit.advance (h : Credit M T b f R U) (hb : ∀ l, M.IsBase (fiber b l))
    (hRS : R ⊆ S) (hx : x ∉ M.closure (col b f R j : Set α))
    (hchild : ∃ y ∉ R, y ≠ f ∧ b y = j ∧ circuitStep M b f x y)
    (hmarked : ∀ y, y ≠ f → name b y = .inl j → circuitStep M (name b) f x y → y ∈ S) :
    Credit M T b f S (extend U (.inl j) (tag T c x)) := by
  intro k
  have hu := (h k).trans (M.eRk_mono (trace_mono M T b f hRS k))
  by_cases he : k = j
  · subst k
    rw [extend, if_pos rfl]
    by_cases ht : x ∈ T
    · have hnew : x ∈ trace M T b f S j := ⟨ht,incoming_closed hb hchild hmarked⟩
      have hsub := Set.insert_subset hnew (trace_mono M T b f hRS j)
      have hv := M.eRk_mono hsub
      rw [Matroid.eRk_insert_eq_add_one ⟨all_ground hb x,outside_trace hx⟩] at hv
      have hc : (paid (insert (tag T c x) (U (.inl j)))).card ≤
          (paid (U (.inl j))).card + 1 := by
        simp only [paid,filter_insert]
        split
        · exact card_insert_le _ _
        · omega
      refine (le_trans ?_ (add_le_add_right (h j) 1)).trans hv
      exact_mod_cast hc
    · simpa [paid,filter_insert,tag,ht] using hu
  · rw [extend,if_neg (show (Sum.inl k : ι ⊕ α) ≠ .inl j by simpa using he)]
    exact hu

end Rota.Partial
