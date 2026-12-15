import Arithmetic.Bases.RepeatedPoints.RotaFullReserve
import Arithmetic.Bases.RepeatedPoints.RotaFullCounts
import Arithmetic.Bases.RepeatedPoints.RotaFullMargins

/-! A potential on systems of high flats. The price of newly marking a point
equals the cap on the loss charged to any one active row. -/
noncomputable section
open scoped Classical
namespace Rota.Full.Pruning
open Set Girth

structure Zone (β ι : Type*) [Fintype β] [Fintype ι] (n d L h k m : ℕ) where
  M : Matroid β
  B : ι → Set β
  size : Block L h → ℕ
  buffer : ι → Block L h
  active : Fin L → Set ι
  old : β → Fin L × Bool
  par : Params n d L h k m
  input : Inputs B n
  ground : M.E = univ
  rank : rk M univ = n
  girth : HighGirth M n d
  bases : ∀ i, M.IsBase (B i)
  groups : Groups B n L h k m size buffer active old

variable {β ι : Type*} [Fintype β] [Fintype ι]
  {n d L h k m : ℕ} (Z : Zone β ι n d L h k m)

namespace Zone

def W (F : Fin L → Set β) : Set β := {p ∈ heavy Z.B n k | ∃ r, p ∉ F r}

def U (F : Fin L → Set β) := ultra Z.B n L \ Z.W F

def faults (F : Fin L → Set β) (D : ι → Set β) (r : Fin L) (i : ι) : Set β :=
  {p ∈ Z.B i | p ∉ heavy Z.B n k ∧ (p ∉ F r ∨ p ∈ D i)}

def A (F : Fin L → Set β) (D : ι → Set β) (r : Fin L) : Set ι :=
  {i ∈ Z.active r | (Z.faults F D r i).ncard < price n k}

def T (F : Fin L → Set β) (D : ι → Set β) :=
  pool Z.B n L (Z.A F D) F (Z.W F) D

def score (F : Fin L → Set β) : ℕ := ∑ r, (n - rk Z.M (F r))

def rowCost (F : Fin L → Set β) (D : ι → Set β) (r : Fin L) : ℕ :=
  ∑ i ∈ (Z.active r).toFinset, min (price n k) (Z.faults F D r i).ncard

def cost (F : Fin L → Set β) (D : ι → Set β) :=
  price n k * (Z.W F).ncard + ∑ r, Z.rowCost F D r

structure State (F : Fin L → Set β) (D : ι → Set β) : Prop where
  flat : ∀ r, Closed Z.M (F r)
  high : ∀ r, n-d ≤ rk Z.M (F r)
  reserve : ∀ i, Reserve Z.M n (Z.B i) (F (Z.buffer i).1.1) (D i)
  budget : Z.cost F D ≤ k*n*Z.score F

lemma top : Z.State (fun _ => univ) (fun _ => ∅) := by
  have hh : Closed Z.M univ :=
    Subset.antisymm (subset_univ _) (include_cl Z.ground _)
  constructor
  · exact fun _ => hh
  · intro r; rw [Z.rank]; omega
  · intro i
    refine ⟨empty_subset _,by simp,?_⟩
    rw [union_empty]
    exact hh
  simp [cost,W,rowCost,faults]

variable {Z} {F : Fin L → Set β} {D : ι → Set β}

lemma State.score_bound (s : Z.State F D) : Z.score F ≤ L*d := by
  calc
    _ ≤ ∑ _ : Fin L, d := Finset.sum_le_sum (fun r _ => by have := s.high r; omega)
    _ = _ := by simp

lemma State.cost_bound (s : Z.State F D) : Z.cost F D ≤ k*n*(L*d) :=
  s.budget.trans (Nat.mul_le_mul_left _ s.score_bound)

lemma State.marks (s : Z.State F D) : k^20 * (Z.W F).ncard ≤ n :=
  thin Z.par ((Nat.le_add_right _ _).trans s.cost_bound)

lemma State.few (s : Z.State F D) (r : Fin L) :
    k^20 * (Z.active r \ Z.A F D r).ncard ≤ n := by
  let lost := Z.active r \ Z.A F D r
  apply thin Z.par
  apply le_trans _ s.cost_bound
  apply le_trans _ (Nat.le_add_left _ _)
  apply le_trans _ (Finset.single_le_sum (f := Z.rowCost F D) (fun i _ => Nat.zero_le _)
    (Finset.mem_univ r))
  have hi : lost.toFinset ⊆ (Z.active r).toFinset := by
    intro i hi
    exact mem_toFinset.mpr (mem_toFinset.mp hi).1
  calc
    _ = ∑ _ ∈ lost.toFinset, price n k := by simp [lost,ncard_eq_toFinset_card',mul_comm]
    _ ≤ ∑ i ∈ lost.toFinset, min (price n k) (Z.faults F D r i).ncard := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨ha,hb⟩ := Set.mem_toFinset.mp hi
      exact le_min le_rfl (le_of_not_gt (fun h => hb ⟨ha,h⟩))
    _ ≤ _ := Finset.sum_le_sum_of_subset hi

lemma State.retained (s : Z.State F D) (r : Fin L) : m ≤ 2 * (Z.A F D r).ncard := by
  have h := small_drop Z.par (s.few r)
  have hh := ncard_diff_add_ncard_of_subset (show Z.A F D r ⊆ Z.active r from fun _ hi => hi.1)
  rw [Z.groups.count] at hh
  omega

lemma State.reserved (s : Z.State F D) (i : ι) :
    D i ∩ heavy Z.B n k ⊆ Z.W F := by
  rintro p ⟨hp,hh⟩
  exact ⟨hh,_,((s.reserve i).inside hp).2⟩

lemma ultra_in (Z : Zone β ι n d L h k m) (F : Fin L → Set β) (r : Fin L) : Z.U F ⊆ F r := by
  rintro p ⟨hp,hn⟩
  exact Classical.byContradiction (fun he => hn ⟨Z.par.ultra_heavy Z.B hp,r,he⟩)

end Zone
end Rota.Full.Pruning
