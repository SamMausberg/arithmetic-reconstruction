import Arithmetic.Bases.Types.RotaDenseGuardDef

/-! # Turning arbitrary masks into prescribed inclusions and exclusions -/

noncomputable section
open scoped Classical
open Finset
namespace Rota.Dense
open Binary Repeat

variable {α ι ρ : Type*} [DecidableEq α] {R : Rank α} {n : ℕ} {M : Finset α}
    {P : Projection R n}

def Pick.slack (D : Pick P M) (V : Finset α) := P.r V - credit D.D V

lemma Pick.pay (D : Pick P M) (V : Finset α) :
    credit D.D V + D.slack V = P.r V := Nat.add_sub_of_le (credit_le D V)

def Pick.bonus (D : Pick P M) (X Y : Finset α) :=
  P.r (X ∪ (D.D \ Y)) - (D.D \ Y).card

lemma Pick.bonus_eq (D : Pick P M) (X Y : Finset α) :
    D.bonus X Y + (D.D \ Y).card = P.r (X ∪ (D.D \ Y)) := by
  refine Nat.sub_add_cancel ?_
  rw [← D.base.subrank P.bound sdiff_subset]
  exact P.r.mono subset_union_right

lemma Pick.bonus_le (D : Pick P M) {X Y U : Finset α} (hx : X ⊆ U) (hd : Disjoint U Y) :
    D.bonus X Y ≤ D.slack U := by
  have hh : X ∪ (D.D \ Y) ⊆ U ∪ ((D.D \ Y) \ U) := by
    intro x h
    rcases mem_union.mp h with h|h
    · exact mem_union.mpr (.inl (hx h))
    by_cases hu : x ∈ U
    · exact mem_union.mpr (.inl hu)
    exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨h,hu⟩))
  have hm := (P.r.mono hh).trans (P.bound.union _ _)
  have hc := card_sdiff_add_card_inter (D.D \ Y) U
  have he : (D.D \ Y) ∩ U = U ∩ D.D := by
    ext x
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h ↦ ⟨h.2,h.1.1⟩,fun h ↦ ⟨⟨h.2,disjoint_left.mp hd h.1⟩,h.1⟩⟩
  rw [he] at hc
  have hs := D.pay U
  unfold credit at hs
  have hb := D.bonus_eq X Y
  omega

lemma Pick.left_empty (D : Pick P M) (Y : Finset α) : D.bonus ∅ Y = 0 := by
  rw [bonus,empty_union,D.base.subrank P.bound sdiff_subset,Nat.sub_self]

lemma Pick.right_empty (D : Pick P M) (X : Finset α) : D.bonus X ∅ = 0 := by
  rw [bonus,sdiff_empty,D.base.size]
  exact Nat.sub_eq_zero_of_le (P.bound.top _)

lemma Pick.split_left (D : Pick P M) (X Z Y : Finset α) :
    D.bonus (X ∪ Z) Y ≤ D.bonus X Y + D.bonus Z Y := by
  have h1 := D.bonus_eq X Y
  have h2 := D.bonus_eq Z Y
  have h3 := D.bonus_eq (X ∪ Z) Y
  have h4 := P.r.sub (X ∪ (D.D \ Y)) (Z ∪ (D.D \ Y))
  have h5 := P.r.mono (show D.D \ Y ⊆
    (X ∪ (D.D \ Y)) ∩ (Z ∪ (D.D \ Y)) from
    subset_inter subset_union_right subset_union_right)
  rw [D.base.subrank P.bound sdiff_subset] at h5
  have he : (X ∪ (D.D \ Y)) ∪ (Z ∪ (D.D \ Y)) = (X ∪ Z) ∪ (D.D \ Y) := by
    ext; simp; grind
  rw [he] at h4
  omega

lemma Pick.split_right (D : Pick P M) (X Y Z : Finset α) :
    D.bonus X (Y ∪ Z) ≤ D.bonus X Y + D.bonus X Z := by
  have h1 := D.bonus_eq X Y
  have h2 := D.bonus_eq X Z
  have h3 := D.bonus_eq X (Y ∪ Z)
  have h4 := P.r.sub (X ∪ (D.D \ Y)) (X ∪ (D.D \ Z))
  have h5 := P.r.mono (show (D.D \ Y) ∪ (D.D \ Z) ⊆
    (X ∪ (D.D \ Y)) ∪ (X ∪ (D.D \ Z)) from
    union_subset_union subset_union_right subset_union_right)
  rw [D.base.subrank P.bound (union_subset sdiff_subset sdiff_subset)] at h5
  have he : (X ∪ (D.D \ Y)) ∩ (X ∪ (D.D \ Z)) = X ∪ (D.D \ (Y ∪ Z)) := by
    ext; simp; grind
  have hc : (D.D \ Y) ∩ (D.D \ Z) = D.D \ (Y ∪ Z) := by ext; simp; grind
  have hh := card_union_add_card_inter (D.D \ Y) (D.D \ Z)
  rw [he] at h4
  rw [hc] at hh
  omega

lemma Pick.shore (D : Pick P M) {S : Finset α} (_hs : S ⊆ M) :
    D.bonus S (M \ S) = D.slack S := by
  have hh : D.D \ (M \ S) = S ∩ D.D := by
    ext x
    have h : x ∈ D.D → x ∈ M := fun hx ↦ D.sub hx
    simp
    grind
  rw [bonus,hh,union_eq_left.mpr inter_subset_left]
  rfl

lemma Pick.cut_eq (D : Pick P M) {S : Finset α} (hs : S ⊆ M) :
    P.r S + P.r (M \ S) - P.q = D.bonus S (M \ S) + D.bonus (M \ S) S := by
  have h := D.shore (show M \ S ⊆ M from sdiff_subset)
  rw [sdiff_sdiff_eq_self hs] at h
  rw [D.shore hs,h]
  have h1 := D.split hs
  have h2 := D.pay S
  have h3 := D.pay (M \ S)
  omega

lemma subadditive_sum (f : Finset α → ℕ) (he : f ∅ = 0)
    (hu : ∀ X Y, f (X ∪ Y) ≤ f X + f Y) (X : ι → Finset α) (I : Finset ι) :
    f (I.biUnion X) ≤ ∑ i ∈ I, f (X i) := by
  induction I using Finset.induction_on with
  | empty => simp [he]
  | insert i I hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (hu _ _).trans (Nat.add_le_add_left ih _)

lemma Pick.by_pieces [Fintype ι] [Fintype ρ] (D : Pick P M) (X : ι → Finset α)
    (Y : ρ → Finset α) (V : ι × ρ → Finset α)
    (hv : ∀ i j, X i ⊆ V (i,j)) (hd : ∀ i j, Disjoint (V (i,j)) (Y j)) :
    D.bonus (univ.biUnion X) (univ.biUnion Y) ≤ ∑ e, D.slack (V e) := by
  rw [Fintype.sum_prod_type]
  refine (subadditive_sum (fun S ↦ D.bonus S (univ.biUnion Y))
    (D.left_empty _) (fun S T ↦ D.split_left S T _) X univ).trans ?_
  apply sum_le_sum
  intro i _
  refine (subadditive_sum (D.bonus (X i)) (D.right_empty _) (D.split_right _) Y univ).trans ?_
  exact sum_le_sum fun j _ ↦ D.bonus_le (hv i j) (hd i j)

end Rota.Dense
