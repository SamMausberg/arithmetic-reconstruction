import Arithmetic.Bases.Arrays.RotaRebalanceCycle
import Arithmetic.Bases.Arrays.RotaPartial
import Arithmetic.Bases.Arrays.RotaRegularMatch
import Mathlib.Tactic.Linarith

import Arithmetic.Bases.Packing.RotaCoreDef

/-! Rebalance a partition while preserving the designated colours already
separated and the entire frozen prefix. -/

noncomputable section
namespace Rota.Concentrated
open SparseRows
open Set Matroid Regular
open scoped Classical

variable {α ι : Type*} {M : Matroid α} {T W F X Z : Set α} {b c : α → ι}
    {j l : ι} {t e : ℕ}

private def move (b : α → ι) (j l : ι) (X Z : Set α) (x : α) :=
  if x ∈ X then l else if x ∈ Z then j else b x

private lemma move_eq (hjl : j ≠ l) (hx : X ⊆ part T b j) (hz : Z ⊆ fiber b l \ T) :
    let a := move b j l X Z
    fiber a j = (fiber b j \ X) ∪ Z ∧
    fiber a l = (fiber b l \ Z) ∪ X ∧
    (∀ i, i ≠ j → i ≠ l → fiber a i = fiber b i) ∧
    part T a j = part T b j \ X ∧ part T a l = part T b l ∪ X ∧
    ∀ i, i ≠ j → i ≠ l → part T a i = part T b i := by
  have h1 (x : α) (h : x ∈ X) : x ∈ T ∧ b x = j := hx h
  have h2 (x : α) (h : x ∈ Z) : b x = l ∧ x ∉ T := hz h
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    try intro i hij hil
    ext x
    simp only [fiber,part,move,mem_setOf_eq,mem_diff,mem_union]
    specialize h1 x
    specialize h2 x
    split_ifs <;> grind

private lemma move_sorted (h : Sorted W c b) (hw : W ⊆ T) (hx : X ⊆ part T b j)
    (hz : Z ⊆ fiber b l \ T) (hs : ∀ x ∈ X, x ∈ W → c x ∉ c '' part W b l) :
    Sorted W c (move b j l X Z) := by
  intro x xt y yt he hc
  have hnx : x ∉ Z := fun hz' => (hz hz').2 (hw xt)
  have hny : y ∉ Z := fun hz' => (hz hz').2 (hw yt)
  simp only [move,if_neg hnx,if_neg hny] at he
  by_cases hxx : x ∈ X <;> by_cases hyx : y ∈ X <;> simp only [hxx,hyx,if_true,if_false] at he
  · exact h x xt y yt ((hx hxx).2.trans (hx hyx).2.symm) hc
  · exact False.elim (hs x hxx xt ⟨y,⟨yt,he.symm⟩,hc.symm⟩)
  · exact False.elim (hs y hyx yt ⟨x,⟨xt,he⟩,hc⟩)
  · exact h x xt y yt he hc

variable [Fintype α]

private lemma choose_movable (h : Sorted W c b) (hw : W ⊆ T)
    (hc : 2 * (part T b l).ncard + e + 1 < (part T b j).ncard) :
    ∃ A ⊆ part T b j, A.ncard = (part T b l).ncard + e + 1 ∧
      ∀ x ∈ A, x ∈ W → c x ∉ c '' part W b l := by
  let E := {x ∈ part T b j | x ∈ W ∧ c x ∈ c '' part W b l}
  have he : E.ncard ≤ (part T b l).ncard := by
    refine le_trans ?_ (ncard_image_le (f := c))
    refine ncard_le_ncard_of_injOn c (fun _ h => ?_) ?_
    · obtain ⟨z,hz,he⟩ := h.2.2
      exact ⟨z,⟨hw hz.1,hz.2⟩,he⟩
    intro x hx y hy eq
    exact h x hx.2.1 y hy.2.1 (hx.1.2.trans hy.1.2.symm) eq
  have hs : E ⊆ part T b j := fun _ hx => hx.1
  have hf := ncard_diff_add_ncard_of_subset hs
  obtain ⟨A,ha,hc'⟩ := exists_subset_card_eq
    (show (part T b l).ncard + e + 1 ≤ (part T b j \ E).ncard by omega)
  exact ⟨A,ha.trans diff_subset,hc',fun x hx hn hy =>
    (ha hx).2 ⟨(ha hx).1,hn,hy⟩⟩

private lemma shuffle (ht : Disjoint F T) (hf : (part F b l).ncard ≤ e)
    (hb : ∀ k, M.IsBase (fiber b k)) (h : Sorted W c b) (hw : W ⊆ T)
    (hc : 2 * (part T b l).ncard + e + 1 < (part T b j).ncard) :
    ∃ a : α → ι, (∀ k, M.IsBase (fiber a k)) ∧ Sorted W c a ∧ (∀ x ∈ F, a x = b x) ∧
      (part T a j).ncard^2 + (part T a l).ncard^2 <
        (part T b j).ncard^2 + (part T b l).ncard^2 ∧
      ∀ i, i ≠ j → i ≠ l → part T a i = part T b i := by
  have hjl : j ≠ l := by rintro rfl; omega
  obtain ⟨A,ha,hcard,hs⟩ := choose_movable h hw hc
  have hd : Disjoint (fiber b j) (fiber b l) :=
    Set.disjoint_left.mpr (fun x hx hy => hjl ((show b x = j from hx).symm.trans hy))
  have hA : A ⊆ fiber b j := fun _ h => (ha h).2
  let Y := fiber b l \ (T ∪ F)
  have he : fiber b l \ Y ⊆ part T b l ∪ part F b l := by
    intro x hx
    have hu : x ∈ T ∪ F := by_contra (fun hn => hx.2 ⟨hx.1,hn⟩)
    exact hu.elim (fun h => Or.inl ⟨h,hx.1⟩) (fun h => Or.inr ⟨h,hx.1⟩)
  have hsize : (fiber b l \ Y).ncard < A.ncard :=
    lt_of_le_of_lt ((ncard_le_ncard he).trans (ncard_union_le _ _)) (by omega)
  obtain ⟨X,hx,Z,hz,hxn,-,hj',hl'⟩ :=
    movable_exchange (hb j) (hb l) hd hA (show Y ⊆ fiber b l from diff_subset) hsize
  have hz' : Z ⊆ fiber b l \ T :=
    fun _ hh => ⟨(hz hh).1,fun hu => (hz hh).2 (.inl hu)⟩
  have hx' := hx.trans ha
  obtain ⟨ej,el,ei,uj,ul,ui⟩ := move_eq hjl hx' hz'
  refine ⟨move b j l X Z, ?_, move_sorted h hw hx' hz' (fun x h => hs x (hx h)), ?_, ?_, ui⟩
  · intro i
    by_cases hij : i = j
    · subst i; rw [ej]; exact hj'
    by_cases hil : i = l
    · subst i; rw [el]; exact hl'
    rw [ei i hij hil]
    exact hb i
  · intro x hf'
    have hnx : x ∉ X := fun h => disjoint_left.mp ht hf' (hx' h).1
    have hnz : x ∉ Z := fun h => (hz h).2 (.inr hf')
    simp [move,hnx,hnz]
  · have hd' : Disjoint (part T b l) X := Set.disjoint_left.mpr
      (fun x hl hx => hjl ((hx' hx).2.symm.trans hl.2))
    rw [uj,ul,ncard_union_eq hd']
    have hxp := (ncard_pos (Set.toFinite X)).mpr hxn
    have hxu := ncard_le_ncard hx
    have hsum := ncard_diff_add_ncard_of_subset hx'
    have hlt : (part T b l).ncard < (part T b j \ X).ncard := by omega
    rw [← hsum]
    nlinarith [Nat.mul_lt_mul_of_pos_right hlt hxp]

variable [Fintype ι]

omit [Fintype α] in
private lemma smaller (hjl : j ≠ l) (a b : α → ι)
    (hlt : (part T a j).ncard^2 + (part T a l).ncard^2 <
      (part T b j).ncard^2 + (part T b l).ncard^2)
    (heq : ∀ i, i ≠ j → i ≠ l → part T a i = part T b i) :
    (∑ i, (part T a i).ncard^2) < ∑ i, (part T b i).ncard^2 := by
  let I := Finset.univ.erase l
  have hj : j ∈ I := Finset.mem_erase.mpr ⟨hjl,Finset.mem_univ _⟩
  have eq (c : α → ι) : (∑ i, (part T c i).ncard^2) =
      (∑ i ∈ I.erase j, (part T c i).ncard^2) +
      ((part T c j).ncard^2 + (part T c l).ncard^2) := by
    rw [← add_assoc, Finset.sum_erase_add _ _ hj]
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ l)).symm
  rw [eq a,eq b]
  apply Nat.add_lt_add_of_le_of_lt _ hlt
  apply le_of_eq
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [heq i (Finset.mem_erase.mp hi).1 (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1]

def Given (M : Matroid α) (c b : α → ι) (F W : Set α) (a : α → ι) : Prop :=
  (∀ j, M.IsBase (fiber a j)) ∧ Sorted W c a ∧ ∀ x ∈ F, a x = b x

omit [Fintype α] [Fintype ι] in
lemma Given.eq {a : α → ι} (h : Given M c b F W a) (j : ι) :
    part F a j = part F b j := by
  ext x
  change (x ∈ F ∧ a x = j) ↔ (x ∈ F ∧ b x = j)
  exact and_congr_right fun hx => by rw [h.2.2 x hx]

lemma rebalance (hFT : Disjoint F T) (hf : ∀ l, (part F b l).ncard ≤ e)
    (hw : W ⊆ T) (ht : ∀ i, (part T c i).ncard ≤ t)
    (h : ∃ a, Given M c b F W a) :
    ∃ a, Given M c b F W a ∧ ∀ j, (part T a j).ncard ≤ 2*t+e+1 := by
  let G := Finset.univ.filter (Given M c b F W)
  obtain ⟨a₀,ha₀⟩ := h
  have hg : G.Nonempty := ⟨a₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha₀⟩⟩
  let value (a : α → ι) := ∑ i, (part T a i).ncard^2
  obtain ⟨a,ha,hmin⟩ := G.exists_min_image value hg
  have ha' := (Finset.mem_filter.mp ha).2
  refine ⟨a,ha',?_⟩
  intro j
  have hlight : ∃ l, (part T a l).ncard ≤ t := by
    by_contra! hno
    have hh := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
      ⟨j,Finset.mem_univ _⟩ (fun i _ => lt_of_le_of_lt (ht i) (hno i))
    rw [← count_all,← count_all] at hh
    exact hh.false
  obtain ⟨l,hl⟩ := hlight
  by_contra! hlarge
  have hjl : j ≠ l := by rintro rfl; omega
  have hfl : (part F a l).ncard ≤ e := by rw [ha'.eq]; exact hf l
  obtain ⟨a',ha₁,ha₂,ha₃,hlt,heq⟩ := shuffle hFT hfl ha'.1 ha'.2.1 hw
    (show 2 * (part T a l).ncard + e + 1 < (part T a j).ncard by omega)
  exact (smaller hjl a' a hlt heq).not_ge
    (hmin a' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha₁,ha₂,
      fun x hx => (ha₃ x hx).trans (ha'.2.2 x hx)⟩))

end Rota.Concentrated
