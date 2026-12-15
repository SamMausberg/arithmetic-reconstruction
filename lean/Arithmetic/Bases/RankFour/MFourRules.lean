import Arithmetic.Bases.RankFour.MFourMasks

/-! Clauses for parallel classes and the rank bounds between complementary slots. -/
noncomputable section
open Set
namespace Rota.FourSlots
open Delta Resolution

def part (r i k l : ℕ) : List ℕ := [pos r i,pos r k,pos r l]

/-- Literal witnessing an increase in rank upon insertion of y at t = 0 or 1. -/
def witness (j x y t : ℕ) : ℕ := if t = 0 then sing j y else edge j x y

namespace Table
variable {α : Type*} (T : Table α)

lemma left (j i k : ℕ) : Clause T.v (bit (sing j i)) (bit (edge j i k)) := by
  intro hp hn
  have h := (T.v_edge j i k).mp (hn _ (by simp))
  exact hp _ (by simp) ((T.v_sing j i).mpr ((T.Q _).ind_pair_iff.mp h).1)

lemma parallel [Finite α] (j i k l : ℕ) :
    Clause T.v (bit (edge j i l) ||| bit (edge j k l))
    (bit (edge j i k) ||| bit (sing j l)) := by
  intro hp hn
  have h := (T.v_edge j i k).mp (hn _ (by simp [Nat.testBit_or]))
  have hl := (T.v_sing j l).mp (hn _ (by simp [Nat.testBit_or]))
  obtain ⟨hi,hk⟩ := (T.Q _).pair_live h
  have hu : T.entry l ∈ (T.Q (f4 j)).live := hl
  apply ((T.Q _).pair_cl_iff hi hk).mp h
  have ha : (T.Q (f4 j)).cl {T.entry i} = (T.Q (f4 j)).cl {T.entry l} := by
    by_contra h'
    exact hp _ (by simp [Nat.testBit_or]) ((T.v_edge j i l).mpr
      (((T.Q _).pair_cl_iff hi hu).mpr h'))
  have hb : (T.Q (f4 j)).cl {T.entry k} = (T.Q (f4 j)).cl {T.entry l} := by
    by_contra h'
    exact hp _ (by simp [Nat.testBit_or]) ((T.v_edge j k l).mpr
      (((T.Q _).pair_cl_iff hk hu).mpr h'))
  exact ha.trans hb.symm

lemma part_rank [Finite α] (r i k l : ℕ) :
    T.R (T.points (part r i k l)) = (part r i k l).toFinset.card := by
  have aux {a} (ha : a ∈ part r i k l) : ∃ z, a = pos r z := by
    simp [part] at ha
    rcases ha with rfl|rfl|rfl
    · exact ⟨i,rfl⟩
    · exact ⟨k,rfl⟩
    · exact ⟨l,rfl⟩
  have hs : T.points (part r i k l) ⊆ range (T.row r) := by
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨z,rfl⟩ := aux ha
    exact ⟨_, (T.at_pos _ _).symm⟩
  have hi : InjOn T.entry {a | a ∈ part r i k l} := by
    intro a ha b hb h
    obtain ⟨z,rfl⟩ := aux ha
    obtain ⟨u,rfl⟩ := aux hb
    rw [T.at_pos,T.at_pos] at h
    have hh : z % 4 = u % 4 := congrArg Fin.val (T.rowInj r h)
    simp [pos,hh]
  rw [T.R.subrank (T.rowBase r).2 hs, points, ncard_image_of_injOn hi]
  rw [← ncard_coe_finset]
  congr 1
  ext
  simp

lemma step [Finite α] (j i k l r u t b h : ℕ) :
    let K := part r i k l
    let a := K.toFinset.card
    let y := pos (r+1) u
    let d := 2*(b%2)
    let g := min h a
    Clause T.v (more j K (t%2) ||| more d (y::K) g ||| more (d+1) (y::K) (a-g))
      (bit (witness j (pos r i) y (t%2))) := by
  intro K a y d g hp hn
  have hq : T.Q (f4 j) (T.points K) ≤ t%2 := by
    by_contra! hh
    obtain ⟨v,hv,h'⟩ := T.hit hh
    exact hp v (by simp [Nat.testBit_or,hv]) h'
  have hd : T.Q (f4 d) (T.points (y::K)) ≤ g := by
    by_contra! hh
    obtain ⟨v,hv,h'⟩ := T.hit hh
    exact hp v (by simp [Nat.testBit_or,hv]) h'
  have hd' : T.Q (f4 (d+1)) (T.points (y::K)) ≤ a-g := by
    by_contra! hh
    obtain ⟨v,hv,h'⟩ := T.hit hh
    exact hp v (by simp [Nat.testBit_or,hv]) h'
  have ha : T.R (T.points (y::K)) ≤ a := by
    have hg : g ≤ a := min_le_right _ _
    have le : T.R (T.points (y::K)) ≤ T.Q (f4 d) (T.points (y::K)) +
        T.Q (f4 (d+1)) (T.points (y::K)) := by
      rcases (show d = 0 ∨ d = 2 by unfold d; omega) with he|he
      · rw [he]; exact T.ok.first _
      · rw [he]; exact T.ok.second _
    omega
  have he : T.points (y::K) = insert (T.entry y) (T.points K) := by
    unfold points
    rw [← image_insert_eq]
    congr 1
    ext
    simp
  have hin : t%2 < T.Q (f4 j) (T.points (y::K)) := by
    have hy := hn (witness j (pos r i) y (t%2)) (by simp)
    rcases (show t%2 = 0 ∨ t%2 = 1 by omega) with h0|h1
    · rw [h0,witness,if_pos rfl] at hy
      rw [he,h0]
      have hu := (T.v_sing _ _).mp hy
      exact hu.ge.trans ((T.Q _).mono (singleton_subset_iff.mpr (mem_insert _ _)))
    · rw [h1,witness,if_neg (by decide)] at hy
      rw [he,h1]
      have hu := (T.v_edge _ _ _).mp hy
      have hm : T.entry (pos r i) ∈ T.points K :=
        ⟨_,show pos r i ∈ K by simp [K,part],rfl⟩
      exact hu.ge.trans ((T.Q _).mono (pair_subset_iff.mpr ⟨Or.inr hm,Or.inl rfl⟩))
  rw [he] at ha hin
  have hcap := T.ok.inc (f4 j) (T.points K) (T.entry y)
  have ha' : T.R (T.points K) = a := T.part_rank _ _ _ _
  omega

end Table
end Rota.FourSlots
