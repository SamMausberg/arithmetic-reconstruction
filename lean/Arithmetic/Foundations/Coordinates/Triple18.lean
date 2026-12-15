import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Repair of triples

The distributive defect is symmetric and is 1-Lipschitz for the sum of
the three subspace distances. The target of an edit can be any subspace.
-/

namespace Triple18
open Module
noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def dim (A : Submodule K V) : ℕ := finrank K A

def cost (A B : Submodule K V) : ℕ := dim A + dim B - 2 * dim (A ⊓ B)

def defect (X Y Z : Submodule K V) : ℕ :=
  dim (X ⊓ (Y ⊔ Z)) - dim ((X ⊓ Y) ⊔ (X ⊓ Z))

variable [FiniteDimensional K V]

lemma mono {A B : Submodule K V} (h : A ≤ B) : dim A ≤ dim B :=
  Submodule.finrank_mono h

lemma valuation (A B : Submodule K V) :
    dim (A ⊔ B) + dim (A ⊓ B) = dim A + dim B :=
  A.finrank_sup_add_finrank_inf_eq B

theorem inclusion_exclusion (X Y Z : Submodule K V) :
    defect X Y Z + dim (X ⊔ (Y ⊔ Z)) + dim (X ⊓ Y) + dim (X ⊓ Z) + dim (Y ⊓ Z) =
      dim X + dim Y + dim Z + dim (X ⊓ (Y ⊓ Z)) := by
  have h₁ := valuation (X ⊓ Y) (X ⊓ Z)
  rw [inf_inf_inf_comm, inf_idem] at h₁
  have h₂ := valuation X (Y ⊔ Z)
  have h₃ := valuation Y Z
  have h₄ := mono (le_inf_sup (a := X) (b := Y) (c := Z))
  unfold defect
  omega

theorem swap_left (X Y Z : Submodule K V) :
    defect X Y Z = defect Y X Z := by
  have h := inclusion_exclusion X Y Z
  have h' := inclusion_exclusion Y X Z
  rw [sup_left_comm Y, inf_left_comm Y, inf_comm Y X] at h'
  omega

omit [FiniteDimensional K V] in
theorem swap_right (X Y Z : Submodule K V) :
    defect X Y Z = defect X Z Y := by
  unfold defect
  rw [sup_comm Y Z, sup_comm (X ⊓ Y)]

lemma increments (A : Submodule K V) {B C : Submodule K V} (h : B ≤ C) :
    dim (A ⊓ C) + dim B ≤ dim (A ⊓ B) + dim C ∧
    dim (A ⊔ C) + dim B ≤ dim (A ⊔ B) + dim C := by
  have h₁ := valuation A B
  have h₂ := valuation A C
  have h₃ := mono (inf_le_inf_left A h)
  have h₄ := mono (sup_le_sup_left h A)
  omega

lemma nested (X Y : Submodule K V) {B C : Submodule K V} (h : B ≤ C) :
    defect X Y B + dim B ≤ defect X Y C + dim C ∧
    defect X Y C + dim B ≤ defect X Y B + dim C := by
  have h₁ := (increments X (sup_le_sup_left h Y)).1
  have h₂ := (increments (X ⊓ Y) (inf_le_inf_left X h)).2
  have h₃ := increments X h
  have h₄ := increments Y h
  have h₅ := mono (inf_le_inf_left X (sup_le_sup_left h Y))
  have h₆ := mono (sup_le_sup_left (inf_le_inf_left X h) (X ⊓ Y))
  have h₇ := mono h
  unfold defect
  omega

/-- Intersecting the two endpoints allows both deletions and additions. -/
theorem edit (X Y B C : Submodule K V) :
    defect X Y B ≤ defect X Y C + cost B C := by
  have h₁ := (nested X Y (inf_le_left (a := B) (b := C))).2
  have h₂ := (nested X Y (inf_le_right (a := B) (b := C))).1
  unfold cost
  omega

theorem lipschitz (X Y Z X' Y' Z' : Submodule K V) :
    defect X Y Z ≤ defect X' Y' Z' + cost X X' + cost Y Y' + cost Z Z' := by
  have h₁ := edit Z Y X X'
  rw [swap_left Z Y X, swap_right Y Z X, swap_left Y X Z,
    swap_left Z Y X', swap_right Y Z X', swap_left Y X' Z] at h₁
  have h₂ := edit X' Z Y Y'
  rw [swap_right X' Z Y, swap_right X' Z Y'] at h₂
  have h₃ := edit X' Y' Z Z'
  omega

variable {ι : Type*}

/-- Subspaces supported on subsets of a fixed basis. -/
def axes (b : Basis ι K V) (S : Set ι) := Submodule.span K (b '' S)

omit [FiniteDimensional K V] in
lemma axes_inf (b : Basis ι K V) (S T : Set ι) :
    axes b S ⊓ axes b T = axes b (S ∩ T) := by
  ext v
  rw [Submodule.mem_inf, axes, axes, axes, b.mem_span_image,
    b.mem_span_image, b.mem_span_image, Set.subset_inter_iff]

omit [FiniteDimensional K V] in
lemma axes_sup (b : Basis ι K V) (S T : Set ι) :
    axes b S ⊔ axes b T = axes b (S ∪ T) := by
  rw [axes, axes, axes, Set.image_union, Submodule.span_union]

omit [FiniteDimensional K V] in
lemma coordinate_zero (b : Basis ι K V) (S T R : Set ι) :
    defect (axes b S) (axes b T) (axes b R) = 0 := by
  rw [defect, axes_sup, axes_inf, axes_inf, axes_inf, axes_sup,
    Set.inter_union_distrib_left, Nat.sub_self]

theorem repair_lower (X Y Z : Submodule K V) (b : Basis ι K V) (S T R : Set ι) :
    defect X Y Z ≤ cost X (axes b S) + cost Y (axes b T) + cost Z (axes b R) := by
  simpa only [coordinate_zero, zero_add] using
    lipschitz X Y Z (axes b S) (axes b T) (axes b R)

/-- Grouping labels cannot increase the edit bill. -/
theorem cost_sup (A B C D : Submodule K V) :
    cost (A ⊔ B) (C ⊔ D) ≤ cost A C + cost B D := by
  have h : (A ⊓ C) ⊔ (B ⊓ D) ≤ (A ⊔ B) ⊓ (C ⊔ D) :=
    le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right)
  have h₁ := (increments A (inf_le_left (a := B) (b := D))).2
  have h₂ := (increments C (inf_le_right (a := B) (b := D))).2
  have h₃ := (increments (B ⊓ D) (inf_le_left (a := A) (b := C))).2
  have h₄ := (increments (B ⊓ D) (inf_le_right (a := A) (b := C))).2
  rw [sup_comm (B ⊓ D) A, sup_comm (B ⊓ D) (A ⊓ C)] at h₃
  rw [sup_comm (B ⊓ D) C, sup_comm (B ⊓ D) (A ⊓ C)] at h₄
  have h₅ := mono h
  unfold cost
  omega

variable {α : Type*}

theorem cost_sum (s : Finset α) (A B : α → Submodule K V) :
    cost (s.sup A) (s.sup B) ≤ ∑ i ∈ s, cost (A i) (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cost, two_mul]
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert hi]
    exact (cost_sup _ _ _ _).trans (Nat.add_le_add_left ih _)

omit [FiniteDimensional K V] in
lemma axes_sum (s : Finset α) (b : Basis ι K V) (S : α → Set ι) :
    s.sup (fun i => axes b (S i)) = axes b (s.sup S) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [axes]
  | @insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih, axes_sup]
    rfl

theorem grouped_lower (s : Finset α) (A : α → Submodule K V) (P Q : Submodule K V)
    (b : Basis ι K V) (S : α → Set ι) (T R : Set ι) :
    defect (s.sup A) P Q ≤
      (∑ i ∈ s, cost (A i) (axes b (S i))) + cost P (axes b T) + cost Q (axes b R) := by
  have h := cost_sum s A (fun i => axes b (S i))
  rw [axes_sum] at h
  exact (repair_lower _ _ _ b (s.sup S) T R).trans
    (Nat.add_le_add_right (Nat.add_le_add_right h _) _)

omit [FiniteDimensional K V] in
lemma dim_bot : dim (⊥ : Submodule K V) = 0 := by
  simp [dim]

theorem disjoint_formula {U P Q : Submodule K V}
    (h₁ : Disjoint U P) (h₂ : Disjoint U Q) (h₃ : Disjoint P Q) :
    defect U P Q + dim (U ⊔ (P ⊔ Q)) = dim U + dim P + dim Q := by
  have h := inclusion_exclusion U P Q
  simpa only [h₁.eq_bot, h₂.eq_bot, h₃.eq_bot, inf_bot_eq, dim_bot, add_zero] using h

/-- The edit deletes exactly the part of P dependent on the other labels. -/
theorem complement_edit {U P Q : Submodule K V}
    (h₁ : Disjoint U P) (h₃ : Disjoint P Q) :
    ∃ P' ≤ P, Disjoint P' (U ⊔ Q) ∧ cost P P' = defect U P Q := by
  let I := P ⊓ (U ⊔ Q)
  obtain ⟨C, hc⟩ := I.exists_isCompl
  have hi : I ≤ P := inf_le_left
  have hs : I ⊔ (C ⊓ P) = P := by
    rw [← sup_inf_assoc_of_le C hi, hc.codisjoint.eq_top, top_inf_eq]
  refine ⟨C ⊓ P, inf_le_right, ?_, ?_⟩
  · rw [disjoint_iff, inf_assoc]
    exact hc.disjoint.symm.eq_bot
  · have he := valuation I (C ⊓ P)
    rw [hs, ← inf_assoc, hc.disjoint.eq_bot, bot_inf_eq, dim_bot] at he
    rw [swap_left, defect, h₁.symm.eq_bot, h₃.eq_bot, sup_idem, dim_bot,
      Nat.sub_zero, cost, inf_eq_right.mpr inf_le_right]
    change dim P + dim (C ⊓ P) - 2 * dim (C ⊓ P) = dim I
    omega

/-! Construct a common basis for the surviving labels. -/

open Submodule

omit [FiniteDimensional K V] in
lemma pick (P : Submodule K V) :
    ∃ S : Set V, LinearIndepOn K id S ∧ span K S = P := by
  obtain ⟨S, _, he, hi⟩ := exists_linearIndependent K (P : Set V)
  exact ⟨S, hi, he.trans P.span_eq⟩

lemma sum_bound (s : Finset α) (A : α → Submodule K V) :
    dim (s.sup A) ≤ ∑ i ∈ s, dim (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dim_bot]
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    have h := valuation (A i) (s.sup A)
    omega

/-- Join bases along a direct sum, retaining the subset for each label. -/
lemma direct_basis (s : Finset α) (A : α → Submodule K V)
    (direct : dim (s.sup A) = ∑ i ∈ s, dim (A i)) :
    ∃ W : Set V, LinearIndepOn K id W ∧ span K W = s.sup A ∧
      ∀ i ∈ s, ∃ S ⊆ W, span K S = A i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, linearIndependent_empty K V, by simp, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi] at direct
    have he := valuation (A i) (s.sup A)
    have hb := sum_bound s A
    have hd : Disjoint (A i) (s.sup A) := by
      rw [disjoint_iff, ← Submodule.finrank_eq_zero]
      change dim (A i ⊓ s.sup A) = 0
      omega
    obtain ⟨W, hw, ew, hw'⟩ := ih (by omega)
    obtain ⟨T, ht, et⟩ := pick (A i)
    refine ⟨T ∪ W, ht.union hw ?_, ?_, ?_⟩
    · simpa only [Set.image_id, et, ew] using hd
    · rw [span_union, et, ew, Finset.sup_insert]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact ⟨T, Set.subset_union_left, et⟩
      · obtain ⟨S, hs, es⟩ := hw' j h
        exact ⟨S, Set.subset_union_of_subset_right hs T, es⟩

omit [FiniteDimensional K V] in
lemma extend_axes {W S : Set V} (hw : LinearIndepOn K id W) (hs : S ⊆ W) :
    ∃ J, axes (Basis.extend hw) J = span K S := by
  have h : S ⊆ Set.range (Basis.extend hw) := by
    rw [Basis.range_extend]
    exact hs.trans (Basis.subset_extend hw)
  exact ⟨(Basis.extend hw) ⁻¹' S, by rw [axes, Set.image_preimage_eq_of_subset h]⟩

theorem direct_coordinate (s : Finset α) (A : α → Submodule K V) (P Q : Submodule K V)
    (direct : dim (s.sup A) = ∑ i ∈ s, dim (A i))
    (hQ : Disjoint (s.sup A) Q) (hP : Disjoint P (s.sup A ⊔ Q)) :
    ∃ (I : Set V) (b : Basis I K V) (S : α → Set I) (T R : Set I),
      (∀ i ∈ s, axes b (S i) = A i) ∧ axes b T = P ∧ axes b R = Q := by
  classical
  obtain ⟨W, hw, ew, hw'⟩ := direct_basis s A direct
  obtain ⟨T, ht, et⟩ := pick P
  obtain ⟨R, hr, er⟩ := pick Q
  have hwr : LinearIndepOn K id (W ∪ R) :=
    hw.union hr (by simpa only [Set.image_id, ew, er] using hQ)
  have hall : LinearIndepOn K id (T ∪ (W ∪ R)) :=
    ht.union hwr (by simpa only [Set.image_id, span_union, et, ew, er] using hP)
  obtain ⟨T', et'⟩ := extend_axes hall (Set.subset_union_left (s := T))
  obtain ⟨R', er'⟩ := extend_axes hall
    (Set.subset_union_of_subset_right (Set.subset_union_right (t := R)) T)
  have pieces : ∀ i, ∃ J, i ∈ s → axes (Basis.extend hall) J = A i := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨S, hs, es⟩ := hw' i hi
      obtain ⟨J, ej⟩ := extend_axes hall
        (Set.subset_union_of_subset_right (Set.subset_union_of_subset_left hs R) T)
      exact ⟨J, fun _ => ej.trans es⟩
    · exact ⟨∅, fun h => (hi h).elim⟩
  choose S hS using pieces
  exact ⟨_, Basis.extend hall, S, T', R', hS, et'.trans et, er'.trans er⟩

/-- The candidate bills range over all common bases and all label subsets. -/
def bills (s : Finset α) (A : α → Submodule K V) (P Q : Submodule K V) : Set ℕ :=
  {n | ∃ (I : Set V) (b : Basis I K V) (S : α → Set I) (T R : Set I),
    n = (∑ i ∈ s, cost (A i) (axes b (S i))) + cost P (axes b T) + cost Q (axes b R)}

omit [FiniteDimensional K V] in
lemma cost_self (A : Submodule K V) : cost A A = 0 := by
  simp [cost, two_mul]

/-- The repair minimum is the rank shortfall. An optimal repair changes P
alone, by removal. No restriction is placed on competing repairs. -/
theorem repair_exact (s : Finset α) (A : α → Submodule K V) (P Q : Submodule K V)
    (direct : dim (s.sup A) = ∑ i ∈ s, dim (A i))
    (h₁ : Disjoint (s.sup A) P) (h₂ : Disjoint (s.sup A) Q) (h₃ : Disjoint P Q) :
    let d := (∑ i ∈ s, dim (A i)) + dim P + dim Q - dim (s.sup A ⊔ (P ⊔ Q))
    IsLeast (bills s A P Q) d ∧
      ∃ (I : Set V) (b : Basis I K V) (S : α → Set I) (T R : Set I),
        (∀ i ∈ s, axes b (S i) = A i) ∧ axes b R = Q ∧ axes b T ≤ P ∧
        cost P (axes b T) = d := by
  dsimp only
  rw [← direct, ← disjoint_formula h₁ h₂ h₃, Nat.add_sub_cancel]
  obtain ⟨P', hp, hd, hc⟩ := complement_edit h₁ h₃
  obtain ⟨I, b, S, T, R, hs, ht, hr⟩ := direct_coordinate s A P' Q direct h₂ hd
  refine ⟨⟨⟨I, b, S, T, R, ?_⟩, ?_⟩, I, b, S, T, R, hs, hr, ht ▸ hp, ht ▸ hc⟩
  · have zero : (∑ i ∈ s, cost (A i) (axes b (S i))) = 0 :=
      Finset.sum_eq_zero (fun i hi => by rw [hs i hi, cost_self])
    rw [zero, ht, hr, cost_self, hc, zero_add, add_zero]
  · rintro n ⟨J, c, S', T', R', rfl⟩
    exact grouped_lower s A P Q c S' T' R'

end
end Triple18
