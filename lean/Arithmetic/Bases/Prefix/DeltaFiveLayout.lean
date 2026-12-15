import Arithmetic.Bases.Prefix.DeltaTwoBases
import Arithmetic.Bases.RankFour.JunoStatements
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The two plus three layout in rank five

The ordinary pair D is used twice. Each pair of the complementary
triple U is used once. The two outer columns and the three remaining
columns can be treated in different contractions.
-/
noncomputable section
open Set Function
namespace Rota.Delta.Five

abbrev I := Fin 3

variable {α : Type*} {M : Rank α} {E D U : Set α}
  {B : I → Set α} {p q u : I → α}

lemma range3 (f : I → α) : range f = {f 0,f 1,f 2} := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  simp only [mem_insert_iff,mem_singleton_iff]
  rintro (rfl|rfl|rfl) <;> exact mem_range_self _

lemma range5 (f : Fin 5 → α) : range f = {f 0,f 1,f 2,f 3,f 4} := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  simp only [mem_insert_iff,mem_singleton_iff]
  rintro (rfl|rfl|rfl|rfl|rfl) <;> exact mem_range_self _

lemma bij_range {f : I → α} {S : Set α} (h : BijOn f univ S) : range f = S := by
  rw [← image_univ,h.image_eq]

lemma triple_bij {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    BijOn ![a,b,c] univ ({a,b,c} : Set α) := by
  have he : range ![a,b,c] = ({a,b,c} : Set α) := range3 _
  have hi : Injective ![a,b,c] := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hab,Ne.symm hac,Ne.symm hbc]
  simpa only [image_univ,he] using hi.injOn (s := univ) |>.bijOn_image

lemma triple_drop (h : BijOn u univ U) (i : I) :
    U \ {u i} = {u (i+1),u (i+2)} := by
  have hi : Injective u := fun _ _ eq ↦ h.injOn (mem_univ _) (mem_univ _) eq
  have hn : ∀ i : I, i ≠ i+1 ∧ i ≠ i+2 := by decide
  have h₁ := hi.ne (hn i).1
  have h₂ := hi.ne (hn i).2
  have he : U = {u i,u (i+1),u (i+2)} := by
    rw [← bij_range h]
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      rcases (show ∀ i j : I, j = i ∨ j = i+1 ∨ j = i+2 by decide) i j with h|h|h <;>
        simp [h]
    simp only [mem_insert_iff,mem_singleton_iff]
    rintro (rfl|rfl|rfl) <;> exact mem_range_self _
  rw [he]
  ext x
  simp only [mem_diff,mem_insert_iff,mem_singleton_iff]
  grind

/-- The double edge and the directed triangle on five columns. -/
def pattern : Fin 5 → Fin 5 := ![1,0,3,4,2]

/-- A complete array with prescribed relative order of the ordinary rows. -/
def Solved (M : Rank α) (E : Set α) (B : I → Set α) : Prop :=
  ∃ (a b : Fin 5 → α) (f : I → Fin 5 → α),
    range a = E ∧ range b = E ∧ b = a ∘ pattern ∧ (∀ i, range (f i) = B i) ∧
      ∀ j, M (insert (a j) (insert (b j) (range fun i ↦ f i j))) = 5

lemma Solved.relabel (e : Equiv.Perm I) (h : Solved M E (B ∘ e)) : Solved M E B := by
  obtain ⟨a,b,f,ha,hb,ho,hf,hg⟩ := h
  refine ⟨a,b,f ∘ e.symm,ha,hb,ho,?_,?_⟩
  · intro i
    simp only [comp_apply,hf,e.apply_symm_apply]
  intro j
  have he : range (fun i ↦ (f ∘ e.symm) i j) = range (fun i ↦ f i j) := by
    change range ((fun i ↦ f i j) ∘ e.symm) = _
    rw [range_comp,e.symm.surjective.range_eq,image_univ]
  rw [he]
  exact hg j

/-- Split E into two blocks of sizes two and three. -/
structure Blocks (M : Rank α) (E D U : Set α) : Prop where
  base : M.Base E
  union : D ∪ U = E
  disj : Disjoint D U
  two : D.ncard = 2
  three : U.ncard = 3

/-- Three bases supplied by the distinguished rows. -/
def Bases (M : Rank α) (B : I → Set α) := ∀ i, M.Base (B i)

/-- The two selected labels in each row. -/
def Chosen (B : I → Set α) (p q : I → α) : Prop :=
  ∀ i, p i ∈ B i ∧ q i ∈ B i ∧ p i ≠ q i

def rest (B : I → Set α) (p q : I → α) (i : I) := B i \ {p i,q i}

def lifts (M : Rank α) (U : Set α) (u : I → α) (i : I) := M.over (U \ {u i})

/-- Two outer columns, with one valid assignment of the residual triples
    to the three lifts. -/
structure Plan (M : Rank α) (B : I → Set α) (D U : Set α) (p q u : I → α) : Prop where
  bij : BijOn u univ U
  labels : Chosen B p q
  left : M.over D (range p) = 3
  right : M.over D (range q) = 3
  assigned : ∀ i, (lifts M U u i).Base (rest B p q i)

lemma Plan.swap (h : Plan M B D U p q u) : Plan M B D U q p u := by
  refine ⟨h.bij,?_,h.right,h.left,?_⟩
  · intro i
    obtain ⟨hp,hq,hn⟩ := h.labels i
    exact ⟨hq,hp,hn.symm⟩
  intro i
  rw [rest,pair_comm]
  exact h.assigned i

variable [Finite α]

namespace Blocks
variable (h : Blocks M E D U)
include h

omit [Finite α] in
lemma subD : D ⊆ E := subset_union_left.trans h.union.subset
omit [Finite α] in
lemma subU : U ⊆ E := subset_union_right.trans h.union.subset
lemma rankD : M D = 2 := (M.subrank h.base.2 h.subD).trans h.two
lemma rankU : M U = 3 := (M.subrank h.base.2 h.subU).trans h.three

lemma five : M univ = 5 := by
  rw [← M.base_ncard h.base,← h.union,ncard_union_eq h.disj,h.two,h.three]

lemma rankPair {T : Set α} (hs : T ⊆ U) (ht : T.ncard = 2) : M T = 2 :=
  (M.subrank h.base.2 (hs.trans h.subU)).trans ht

lemma rankDrop (hu : BijOn u univ U) (i : I) : M (U \ {u i}) = 2 := by
  apply h.rankPair diff_subset
  have hh := ncard_diff_singleton_add_one (hu.mapsTo (mem_univ i))
  rw [h.three] at hh
  omega

lemma totalQ : M.over D univ = 3 := by
  have hh := M.over_univ D
  rw [h.five,h.rankD] at hh
  omega

lemma totalR : M.over U univ = 2 := by
  have hh := M.over_univ U
  rw [h.five,h.rankU] at hh
  omega

lemma totalN (hu : BijOn u univ U) (i : I) : lifts M U u i univ = 3 := by
  have hh := M.over_univ (U \ {u i})
  rw [h.five,h.rankDrop hu] at hh
  unfold lifts
  omega

end Blocks

end Rota.Delta.Five
