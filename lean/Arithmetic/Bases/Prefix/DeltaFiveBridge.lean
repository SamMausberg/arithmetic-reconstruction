import Arithmetic.Bases.Prefix.DeltaFiveLayout

/-! Assemble a five-column array from a plan and a solution of its three
    lift problems. If no such array exists, every plan exhibits the
    exceptional alignment of the bridge lemma. -/
noncomputable section
open Set Function
namespace Rota.Delta.Five
open Rota.Juno

variable {α : Type*} {M : Rank α} {E D U : Set α}
  {B : I → Set α} {p q u : I → α}

def combine (a b : α) (f : I → α) : Fin 5 → α := ![a,b,f 0,f 1,f 2]

lemma range_combine (a b : α) (f : I → α) :
    range (combine a b f) = {a,b} ∪ range f := by
  rw [range5,range3,insert_union,singleton_union]
  rfl

lemma combine_tail (a b : α) (f : I → α) (j : I) : combine a b f j.succ.succ = f j := by
  fin_cases j <;> rfl

lemma range_shift (u : I → α) (k : I) : range (fun i ↦ u (i+k)) = range u := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact mem_range_self _
  rintro ⟨i,rfl⟩
  have hs : ∀ i k : I, ∃ j : I, j+k = i := by decide
  obtain ⟨j,hj⟩ := hs i k
  exact ⟨j,congrArg u hj⟩

lemma primeN (hu : BijOn u univ U) (M : Rank α) (i : I) :
    ∃ a, M.over U = (lifts M U u i).over {a} := by
  refine ⟨u i,?_⟩
  rw [lifts,M.over_over,union_singleton,insert_diff_singleton,
    insert_eq_of_mem (hu.mapsTo (mem_univ i))]

variable [Finite α]

lemma solved_of_rainbow (he : Blocks M E D U) (h : Plan M B D U p q u)
    (hsol : Rainbow3 (lifts M U u) (rest B p q)) : Solved M E B := by
  obtain ⟨d,e,_,hde⟩ := ncard_eq_two.mp he.two
  obtain ⟨f,hf,hc⟩ := hsol
  refine ⟨combine d e (fun i ↦ u (i+1)),combine e d (fun i ↦ u (i+2)),
    fun i ↦ combine (p i) (q i) (f i),?_,?_,?_,?_,?_⟩
  · rw [range_combine,range_shift,bij_range h.bij,← hde,he.union]
  · rw [range_combine,range_shift,bij_range h.bij,pair_comm e d,← hde,he.union]
  · funext i
    fin_cases i <;> rfl
  · intro i
    rw [range_combine,bij_range (hf i),rest,union_diff_cancel
      (pair_subset_iff.mpr ⟨(h.labels i).1,(h.labels i).2.1⟩)]
  intro j
  have hj : ∀ j : Fin 5, j = 0 ∨ j = 1 ∨ ∃ i : I, j = i.succ.succ := by decide
  rcases hj j with rfl|rfl|⟨i,rfl⟩
  · change M (insert d (insert e (range p))) = 5
    rw [← singleton_union (a := e),← insert_union,← hde,← M.over_add,h.left,he.rankD]
  · change M (insert e (insert d (range q))) = 5
    rw [← singleton_union (a := d),← insert_union,pair_comm e d,← hde,← M.over_add,h.right,he.rankD]
  simp only [combine_tail]
  rw [← singleton_union (a := u (i+2)),← insert_union,← triple_drop h.bij,← M.over_add,he.rankDrop h.bij]
  exact (congrArg (· + 2) (hc i))

structure Exceptional (M : Rank α) (B : I → Set α) (U : Set α) (p q u : I → α) : Prop where
  simple : ∀ i, ∀ x ∈ rest B p q i, ∀ y ∈ rest B p q i, x ≠ y → M.over U {x,y} = 2
  common : ∀ i j, ∀ x ∈ rest B p q i, ∃ y ∈ rest B p q j, M.over U {x,y} < 2
  second : ∀ i, ∃ j, j ≠ i ∧ (lifts M U u j).Base (rest B p q i)

lemma exceptional_of_plan (bridge : BridgeStatement α) (he : Blocks M E D U)
    (h : Plan M B D U p q u) (hbad : ¬ Solved M E B) :
    Exceptional M B U p q u := by
  obtain ⟨hs,hc,hb⟩ := bridge he.totalR (he.totalN h.bij) (primeN h.bij M)
    h.assigned (fun hh ↦ hbad (solved_of_rainbow he h hh))
  exact ⟨hs,hc,hb⟩

end Rota.Delta.Five
