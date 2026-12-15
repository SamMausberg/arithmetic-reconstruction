import Arithmetic.Bases.Packing.RotaCoreInitial

/-!
# A submodular potential for partial prefixes

The potential differs from the slack in the main packing inequality by
the constant (e+w)n. This representation avoids subtraction of ranks
from the partial contribution of an individual column.
-/
noncomputable section
open scoped Classical
namespace Rota.Concentrated
open Set Matroid Girth Regular

variable {α ι : Type*} [Fintype α] [Fintype ι]
    {M : Matroid α} {c b a : α → ι} {E A I J : Set ι} {D F X Y : Set α} {n : ℕ}

def gain (M : Matroid α) (D : Set α) (b : α → ι) (X : Set α) (j : ι) :=
  rk M (part D b j ∪ X) - rk M X

def value (M : Matroid α) (D : Set α) (b : α → ι) (A : Set ι) (X : Set α) :=
  ∑ j ∈ A.toFinset, gain M D b X j

def potential (M : Matroid α) (c : α → ι) (E I A : Set ι)
    (D : Set α) (a : α → ι) (X : Set α) :=
  (cohort c I \ X).ncard + (I.ncard + E.ncard - A.ncard) * rk M X +
    ∑ j ∈ A.toFinset, rk M (part D a j ∪ X)

lemma value_expand (M : Matroid α) (D : Set α) (a : α → ι) (A : Set ι) (X : Set α) :
    value M D a A X + A.ncard * rk M X = ∑ j ∈ A.toFinset, rk M (part D a j ∪ X) := by
  have he : A.ncard * rk M X = ∑ _j ∈ A.toFinset, rk M X := by
    rw [Finset.sum_const,smul_eq_mul,Set.ncard_eq_toFinset_card']
  rw [he,value,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Nat.sub_add_cancel (rk_mono M subset_union_right)

lemma potential_expand (M : Matroid α) (c : α → ι) (E I A : Set ι)
    (D : Set α) (a : α → ι) (X : Set α) (hw : A.ncard ≤ I.ncard + E.ncard) :
    potential M c E I A D a X =
      (cohort c I \ X).ncard + (I.ncard + E.ncard) * rk M X + value M D a A X := by
  unfold potential
  rw [← value_expand, Nat.sub_mul]
  have := Nat.mul_le_mul_right (rk M X) hw
  omega

lemma value_mono (M : Matroid α) (A : Set ι) (X : Set α)
    (h : D ⊆ F) (he : EqOn b a D) : value M D a A X ≤ value M F b A X := by
  exact Finset.sum_le_sum fun j _ ↦ Nat.sub_le_sub_right
    (rk_mono M (union_subset_union_left _ (part_mono j h he))) _

lemma potential_mono (M : Matroid α) (c : α → ι) (E I A : Set ι)
    (a : α → ι) (X : Set α) (h : D ⊆ F) :
    potential M c E I A D a X ≤ potential M c E I A F a X := by
  refine Nat.add_le_add_left (Finset.sum_le_sum fun j _ ↦ rk_mono M ?_) _
  exact union_subset_union_left _ (part_mono j h (Set.eqOn_refl _ _))

omit [Fintype α] in
lemma value_merge (M : Matroid α) (D : Set α) (a : α → ι) (X : Set α)
    (hd : Disjoint A J) :
    value M D a A X + value M D a J X ≤ value M D a Set.univ X := by
  have h : Disjoint A.toFinset J.toFinset := by simpa using hd
  unfold value
  rw [← Finset.sum_union h]
  exact Finset.sum_le_sum_of_subset (by simp)

omit [Fintype ι] in
lemma gain_decreasing (M : Matroid α) (D : Set α) (a : α → ι)
    (h : X ⊆ Y) (j : ι) : gain M D a Y j ≤ gain M D a X j := by
  let P := part D a j
  have hh := rk_sub M (P ∪ X) Y
  have he := rk_mono M (show X ⊆ (P ∪ X) ∩ Y from subset_inter subset_union_right h)
  rw [Set.union_assoc,union_eq_self_of_subset_left h] at hh
  unfold gain P at *
  omega

lemma value_decreasing (M : Matroid α) (D : Set α) (a : α → ι)
    (A : Set ι) (h : X ⊆ Y) : value M D a A Y ≤ value M D a A X :=
  Finset.sum_le_sum fun j _ ↦ gain_decreasing M D a h j

lemma potential_sub (M : Matroid α) (c : α → ι) (E I A : Set ι)
    (D : Set α) (a : α → ι) (X Y : Set α) :
    potential M c E I A D a (X ∩ Y) + potential M c E I A D a (X ∪ Y) ≤
      potential M c E I A D a X + potential M c E I A D a Y := by
  let O := cohort c I
  have h₁ : (O \ X).ncard + (O \ Y).ncard =
      (O \ (X ∩ Y)).ncard + (O \ (X ∪ Y)).ncard := by
    have hd : O \ (X ∪ Y) = (O \ X) ∩ (O \ Y) := by ext; simp; tauto
    rw [Set.diff_inter,hd]
    exact (Set.ncard_union_add_ncard_inter _ _).symm
  have h₂ := Nat.mul_le_mul_left (I.ncard + E.ncard - A.ncard) (rk_sub M X Y)
  have h₃ (j : ι) : rk M (part D a j ∪ (X ∩ Y)) + rk M (part D a j ∪ (X ∪ Y)) ≤
      rk M (part D a j ∪ X) + rk M (part D a j ∪ Y) := by
    let P := part D a j
    have he : (P ∪ X) ∪ (P ∪ Y) = P ∪ (X ∪ Y) := by ext; simp; tauto
    have hv := rk_sub M (P ∪ X) (P ∪ Y)
    rw [← Set.union_inter_distrib_left,he] at hv
    exact hv
  have h₄ := Finset.sum_le_sum (s := A.toFinset) (fun j _ ↦ h₃ j)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at h₄
  rw [Nat.mul_add,Nat.mul_add] at h₂
  unfold potential
  unfold O at h₁
  omega

lemma capacity_of_value (h : Input M c n) (hd : Disjoint E I)
    (hv : ∀ X, (I.ncard + E.ncard) * (n - rk M X) ≤
      (cohort c I \ X).ncard + value M (cohort c E) b Set.univ X) :
    Capacity M c b E I n := by
  intro X
  have hs := hv X
  have he := value_expand M (cohort c E) b Set.univ X
  have hv' (S : Set ι) (he : S = Set.univ) : S.toFinset = Finset.univ := by
    ext; simp [he]
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,h.card,hv' _ rfl] at he
  have hu := Set.ncard_diff_add_ncard_of_subset
    (show X ∩ cohort c I ⊆ cohort c I from inter_subset_right)
  rw [inter_comm,diff_self_inter,h.count,inter_comm] at hu
  have hw := congrArg (· * rk M X) (h.countGroups hd)
  rw [Nat.mul_sub] at hs
  have hr := Nat.mul_le_mul_left (I.ncard + E.ncard) (h.bound X)
  have hs' := Nat.sub_add_cancel hr
  nlinarith only [hu,he,hs,hw,hs']

end Rota.Concentrated
