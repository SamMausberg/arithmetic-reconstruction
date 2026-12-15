import Arithmetic.Bases.Exchanges.RotaRoutePairs

/-! # Clean repair of sparse defects outside protected columns -/

noncomputable section
namespace Rota.Girth.Route

open Set Matroid Pivot
open scoped Classical

variable {α β ι : Type*} {M : Matroid α} {c : α → ι} {p : α → β}
    {X Y Z U V : ι → ι → α} {P Q : ι → ι → Prop} {n d μ : ℕ}
    {i j k l m a r s t : ι} {S T E : Set ι} {H W : Set α} {x y z : α}

def lock (P : ι → ι → Prop) (j : ι) (S : Set ι) (i l : ι) : Prop :=
  P i l ∨ (l ∈ S ∧ l ≠ j)

def helpers (M : Matroid α) (p : α → β) (P : ι → ι → Prop) (X : ι → ι → α)
    (S : Set ι) (j i : ι) : Set ι :=
  {l | i ∈ outside M (lock P j S) X j l ∧ p (X i j) ∉ seen p X l}

variable [Fintype α] [Fintype ι]
namespace Data
variable (h : Data M c p P n d μ W)
include h

lemma abundance (hX : Layout c X) (hc : Clean p X) (hw : Guard M P W X)
    (hs : S.ncard ≤ n/100) (hj : ¬ M.IsBase (col X j))
    (hl : Four.thin n (M.closure (col X j))) :
    n^2 ≤ 2 * ∑ i, (helpers M p P X S j i).ncard := by
  let D := {i | P i j} ∪ {i | ¬ active M X j i}
  let H := M.closure (col X j)
  have hd : D.ncard ≤ 2*d + d := union_bound (h.freeze j) (h.inactive hX hc hw hj).le
  have hrow (i : ι) : n ≤ (helpers M p P X S j i).ncard + {l | X i l ∈ H}.ncard +
      (μ+2*d+S.ncard) + (@ite ℕ (i ∈ D) (Classical.propDecidable _) n 0) := by
    by_cases hi : i ∈ D
    · rw [if_pos hi]
      omega
    rw [if_neg hi,add_zero]
    simp only [D,Set.mem_union,Set.mem_setOf_eq,not_or,not_not] at hi
    let U := {l | X i l ∈ H} ∪ ({l | p (X i j) ∈ seen p X l} ∪ {l | P i l} ∪ S)
    have hu : U.ncard ≤ {l | X i l ∈ H}.ncard + (μ+2*d+S.ncard) := union_bound
      (le_refl _) (union_bound (union_bound (h.clash hX _) (h.rigid i)) (le_refl _))
    rw [Nat.add_assoc]
    refine h.rows.symm.le.trans ?_
    refine (cover _ U ?_).trans (Nat.add_le_add_left hu _)
    intro l
    by_cases he : l ∈ U
    · exact Or.inr he
    simp only [U,Set.mem_union,Set.mem_setOf_eq,not_or] at he
    exact Or.inl ⟨⟨hi.2,he.1,fun hh ↦ hh.elim hi.1 (fun h' ↦ h'.2 rfl),
      fun hh ↦ hh.elim he.2.1.2 (fun h' ↦ he.2.2 h'.1)⟩,he.2.1.1⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hrow i)
  rw [Finset.sum_const,smul_eq_mul,Finset.card_univ,h.rows,Finset.sum_add_distrib,
    Finset.sum_add_distrib,Finset.sum_add_distrib,sum_rows hX H,sum_if_mem,
    Finset.sum_const,smul_eq_mul,Finset.card_univ,h.rows] at hsum
  have hbound : 4*(μ+2*d+S.ncard+D.ncard) ≤ n := by
    have := h.low
    have := h.huge
    omega
  change 4*H.ncard < n^2 at hl
  nlinarith only [hsum,hl,Nat.mul_le_mul_left n hbound]

lemma many_joint (hX : Layout c X) (hc : Clean p X) (hw : Guard M P W X)
    (hs : S.ncard ≤ n/100) (hj : ¬ M.IsBase (col X j))
    (hl : Four.thin n (M.closure (col X j))) :
    ∃ k m, n ≤ 20*(joint M p (lock P j S) X j k m).ncard := by
  let A := helpers M p P X S j
  let F (i k : ι) := {m | p (X i k) ∈ seen p X m}
  have hav := Pairs.average h.rows h.low A F (fun _ _ ↦ h.clash hX _)
    (h.abundance hX hc hw hs hj hl)
  refine Pairs.choose h.rows h.size.npos _ _ ?_ hav
  intro i k m hi
  exact ⟨hi.1.1,hi.2.1.1,hi.1.2,hi.2.1.2,hi.2.2⟩

lemma repair (hX : Layout c X) (hc : Clean p X) (hw : Guard M P W X)
    (hs : S.ncard ≤ n/100) (hj : ¬ M.IsBase (col X j))
    (hl : Four.thin n (M.closure (col X j))) :
    ∃ Y, Safe c P S {j} X Y ∧ Clean p Y ∧ score M X < score M Y := by
  let Q := lock P j S
  obtain ⟨k,m,hmany⟩ := h.many_joint hX hc hw hs hj hl
  have hn : 0 < (joint M p Q X j k m).ncard := by
    change n ≤ 20*(joint M p Q X j k m).ncard at hmany
    have := h.large
    omega
  obtain ⟨i,hi⟩ := (Set.ncard_pos (Set.toFinite _)).mp hn
  have hne : k ≠ m := by
    rintro rfl
    exact hi.2.2.2.2.1 (in_seen _ _ _ _)
  have hQ (l : ι) (hfree : ¬ Q i l) : {r | Q r l}.ncard ≤ 2*d := by
    exact (Set.ncard_le_ncard fun _ hr ↦ Or.elim hr id fun h' ↦
      (hfree (Or.inr h')).elim).trans (h.freeze l)
  by_contra hno
  have hx : Optimum M c p X Q X := by
    refine ⟨hX,hc,fun _ _ _ ↦ rfl,?_⟩
    intro Y hy hc' hf
    by_contra! hinc
    exact hno ⟨Y,⟨hy,fun i l hp ↦ hf _ _ (Or.inl hp),
      fun l hl hlj i ↦ hf i l (Or.inr ⟨hl,hlj⟩)⟩,hc',hinc⟩
  exact h.no_many_joint hx hne hw (fun _ _ ↦ Or.inl)
    (hQ k hi.1.2.2.2) (hQ m hi.2.1.2.2.2) hmany

end Data

end Rota.Girth.Route
