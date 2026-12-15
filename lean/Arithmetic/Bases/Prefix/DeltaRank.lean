import Mathlib.Combinatorics.Matroid.Rank.ENat

/-! A finite rank-function interface for local arguments in the flag proof. -/

noncomputable section
open Set

namespace Rota.Delta

variable {α : Type*}

/-- A natural-valued rank function. The last condition bounds cardinality. -/
structure Rank (α : Type*) where
  val : Set α → ℕ
  mono : Monotone val
  sub : ∀ A B, val (A ∩ B) + val (A ∪ B) ≤ val A + val B
  cap : ∀ A, val A ≤ A.ncard

instance : CoeFun (Rank α) (fun _ ↦ Set α → ℕ) := ⟨Rank.val⟩

namespace Rank

variable (R : Rank α) {A B C D X Y : Set α} {x y : α}

@[simp] lemma empty : R ∅ = 0 := by
  have h := R.cap ∅
  simpa using h

lemma max (A : Set α) : R A ≤ R univ := R.mono (subset_univ _)

lemma singleton (x : α) : R {x} ≤ 1 := by simpa using R.cap {x}

lemma pair (x y : α) : R {x,y} ≤ 2 := by
  have h := (R.cap {x,y}).trans (ncard_insert_le x {y})
  simpa using h

lemma union_le (A B : Set α) : R (A ∪ B) ≤ R A + R B := by
  exact le_trans (Nat.le_add_left _ _) (R.sub A B)

lemma insert_le (A : Set α) (x : α) : R (insert x A) ≤ R A + 1 := by
  rw [← union_singleton]
  exact (R.union_le _ _).trans (Nat.add_le_add_left (R.singleton x) _)

/-- Diminishing returns, without subtraction. -/
lemma dim (hAB : A ⊆ B) (C : Set α) :
    R (B ∪ C) + R A ≤ R (A ∪ C) + R B := by
  have hs := R.sub B (A ∪ C)
  have hm := R.mono (show A ⊆ B ∩ (A ∪ C) from subset_inter hAB subset_union_left)
  rw [← union_assoc, union_eq_self_of_subset_right hAB] at hs
  omega

lemma dim_insert (hAB : A ⊆ B) (x : α) :
    R (insert x B) + R A ≤ R (insert x A) + R B := by
  simpa only [union_singleton] using R.dim hAB {x}

lemma lift (hAB : A ⊆ B) (hAC : R (A ∪ C) = R A) :
    R (B ∪ C) = R B := by
  have h := R.dim hAB C
  have h' := R.mono (show B ⊆ B ∪ C from subset_union_left)
  omega

lemma extend_eq (hAB : A ⊆ B) (h : R A = R B) (C : Set α) :
    R (A ∪ C) = R (B ∪ C) := by
  have h' := R.mono (union_subset_union_left C hAB)
  have h'' := R.dim hAB C
  omega

/-- Closure includes all loops, including labels outside the original ground. -/
def cl (A : Set α) : Set α := {x | R (insert x A) = R A}

lemma subset_cl (A : Set α) : A ⊆ R.cl A := by
  intro x hx
  show R (insert x A) = R A
  rw [insert_eq_of_mem hx]

lemma cl_mono : Monotone R.cl := by
  intro A B h x hx
  change R (insert x A) = R A at hx
  change R (insert x B) = R B
  have hh := R.dim_insert h x
  have hh' := R.mono (subset_insert x B)
  omega

/-- Rank after contracting a set. The contracted labels remain as loops. -/
def over (A : Set α) : Rank α where
  val B := R (A ∪ B) - R A
  mono := by
    intro X Y h
    exact Nat.sub_le_sub_right (R.mono (union_subset_union_right A h)) _
  sub X Y := by
    have hs := R.sub (A ∪ X) (A ∪ Y)
    rw [← union_inter_distrib_left, ← union_union_distrib_left] at hs
    have hx := R.mono (show A ⊆ A ∪ X from subset_union_left)
    have hy := R.mono (show A ⊆ A ∪ Y from subset_union_left)
    have hi := R.mono (show A ⊆ A ∪ (X ∩ Y) from subset_union_left)
    have hu := R.mono (show A ⊆ A ∪ (X ∪ Y) from subset_union_left)
    omega
  cap X := by
    have h := R.union_le A X
    have h' := R.cap X
    omega

lemma over_add (A B : Set α) : (R.over A) B + R A = R (A ∪ B) := by
  exact Nat.sub_add_cancel (R.mono subset_union_left)

lemma over_le (A B : Set α) : (R.over A) B ≤ R B := by
  have h := R.over_add A B
  have h' := R.union_le A B
  omega

lemma over_anti (hAB : A ⊆ B) (C : Set α) : (R.over B) C ≤ (R.over A) C := by
  have h := R.dim hAB C
  have h' := R.over_add A C
  have h'' := R.over_add B C
  omega

lemma over_univ (A : Set α) : (R.over A) univ + R A = R univ := by
  simpa only [union_univ] using R.over_add A univ

lemma over_over (A B : Set α) : (R.over A).over B = R.over (A ∪ B) := by
  have he : ((R.over A).over B).val = (R.over (A ∪ B)).val := by
    funext C
    have h := (R.over A).over_add B C
    have h' := R.over_add A (B ∪ C)
    rw [← union_assoc] at h'
    have h'' := R.over_add A B
    have h''' := R.over_add (A ∪ B) C
    omega
  cases h₁ : (R.over A).over B
  cases h₂ : R.over (A ∪ B)
  rw [h₁,h₂] at he
  simp only at he
  congr

lemma over_eq_zero (A : Set α) : (R.over A) A = 0 := by
  have h := R.over_add A A
  rw [union_self] at h
  omega

lemma over_insert (A : Set α) (x : α) :
    (R.over A) {x} + R A = R (insert x A) := by
  simpa only [union_singleton] using R.over_add A {x}

lemma mem_cl_iff (A : Set α) (x : α) : x ∈ R.cl A ↔ (R.over A) {x} = 0 := by
  change R (insert x A) = R A ↔ _
  have := R.over_insert A x
  omega

/-- A spanning independent set. -/
def Base (A : Set α) : Prop := R A = R univ ∧ R A = A.ncard

variable [Finite α]

lemma cl_rank (A : Set α) : R (R.cl A) = R A := by
  suffices h : ∀ B ⊆ R.cl A, R (A ∪ B) = R A by
    simpa only [union_eq_self_of_subset_left (R.subset_cl A)] using h (R.cl A) (Subset.refl _)
  intro B
  induction B, Set.toFinite B using Set.Finite.induction_on with
  | empty => simp
  | @insert x B hx hB ih =>
    intro hs
    rw [insert_subset_iff] at hs
    have h := R.cl_mono (show A ⊆ A ∪ B from subset_union_left) hs.1
    change R (insert x (A ∪ B)) = R (A ∪ B) at h
    rw [union_insert, h, ih hs.2]

lemma over_zero_iff : (R.over A) B = 0 ↔ B ⊆ R.cl A := by
  have h := R.over_add A B
  constructor
  · intro h0 x hx
    change R (insert x A) = R A
    have hsub : insert x A ⊆ A ∪ B :=
      insert_subset_iff.mpr ⟨Or.inr hx, subset_union_left⟩
    have h1 := R.mono hsub
    have h2 := R.mono (subset_insert x A)
    omega
  · intro hsub
    have h1 := R.mono (union_subset (R.subset_cl A) hsub)
    have h2 := R.cl_rank A
    omega

lemma cl_closed (A : Set α) : R.cl (R.cl A) = R.cl A := by
  refine Subset.antisymm ?_ (R.subset_cl _)
  apply R.over_zero_iff.mp
  have h := R.over_add A (R.cl (R.cl A))
  rw [union_eq_self_of_subset_left ((R.subset_cl A).trans (R.subset_cl _)),
      R.cl_rank, R.cl_rank] at h
  omega

lemma cl_eq (hAB : A ⊆ B) (h : R A = R B) : R.cl A = R.cl B := by
  have hsub : B ⊆ R.cl A := by
    apply R.over_zero_iff.mp
    have h' := R.over_add A B
    rw [union_eq_self_of_subset_left hAB] at h'
    omega
  exact Subset.antisymm (R.cl_mono hAB) ((R.cl_mono hsub).trans (R.cl_closed _).subset)

lemma subrank (h : R X = X.ncard) (hA : A ⊆ X) : R A = A.ncard := by
  have h' := R.union_le A (X \ A)
  rw [union_diff_cancel hA] at h'
  have h₁ := R.cap (X \ A)
  have h₂ := ncard_diff_add_ncard_of_subset hA
  have h₃ := R.cap A
  omega

lemma inc_le (h : A ⊆ B) : R B + A.ncard ≤ R A + B.ncard := by
  have h' := R.union_le A (B \ A)
  rw [union_diff_cancel h] at h'
  have h₁ := R.cap (B \ A)
  have h₂ := ncard_diff_add_ncard_of_subset h
  omega

lemma exists_outside (h : R A < R B) : ∃ x ∈ B, x ∉ R.cl A := by
  by_contra! hh
  have h' := R.mono (show B ⊆ R.cl A from hh)
  rw [R.cl_rank] at h'
  omega

omit [Finite α] in
lemma ind_pair_iff : R {x,y} = 2 ↔ R {x} = 1 ∧ y ∉ R.cl {x} := by
  change R {x,y} = 2 ↔ R {x} = 1 ∧ ¬ R {y,x} = R {x}
  rw [pair_comm y x]
  have h₁ := R.mono (show {x} ⊆ ({x,y} : Set α) by simp)
  have h₂ := R.insert_le {x} y
  rw [pair_comm y x] at h₂
  have h₃ := R.singleton x
  omega

omit [Finite α] in
lemma ind_pair_ne (h : R {x,y} = 2) : x ≠ y := by
  rintro rfl
  have h' := R.singleton x
  rw [pair_eq_singleton] at h
  omega

lemma exists_partner (hx : R {x} = 1) (hB : 2 ≤ R B) :
    ∃ y ∈ B, R {x,y} = 2 := by
  obtain ⟨y,hy,hxy⟩ := R.exists_outside (show R {x} < R B by omega)
  exact ⟨y,hy,R.ind_pair_iff.mpr ⟨hx,hxy⟩⟩

lemma rank_pos_iff : 0 < R A ↔ ∃ x ∈ A, R {x} = 1 := by
  constructor
  · intro h
    obtain ⟨x,hx,hx'⟩ := R.exists_outside (show R ∅ < R A by simpa)
    refine ⟨x,hx,?_⟩
    change ¬ R (insert x ∅) = R ∅ at hx'
    have h₁ := R.singleton x
    simp only [R.empty, insert_empty_eq] at hx'
    omega
  · rintro ⟨x,hx,hx'⟩
    have := R.mono (singleton_subset_iff.mpr hx)
    omega

lemma rank_two_iff : 2 ≤ R A ↔ ∃ x ∈ A, ∃ y ∈ A, R {x,y} = 2 := by
  constructor
  · intro h
    obtain ⟨x,hx,hx'⟩ := R.rank_pos_iff.mp (show 0 < R A by omega)
    obtain ⟨y,hy,hxy⟩ := R.exists_partner hx' h
    exact ⟨x,hx,y,hy,hxy⟩
  · rintro ⟨x,hx,y,hy,hxy⟩
    exact hxy ▸ R.mono (pair_subset_iff.mpr ⟨hx,hy⟩)


/-- Nonloops of a rank function. -/
def live : Set α := {x | R {x} = 1}

omit [Finite α] in
@[simp] lemma mem_live : x ∈ R.live ↔ R {x} = 1 := Iff.rfl

lemma live_inter_rank (A : Set α) : R (A ∩ R.live) = R A := by
  by_contra h
  have hle := R.mono (show A ∩ R.live ⊆ A from inter_subset_left)
  obtain ⟨x,hx,hx'⟩ := R.exists_outside (lt_of_le_of_ne hle h)
  have hx₁ : x ∉ R.live := fun hh ↦ hx' (R.subset_cl _ ⟨hx,hh⟩)
  have hy := R.insert_le (A ∩ R.live) x
  have hz := R.union_le (A ∩ R.live) {x}
  rw [union_singleton] at hz
  have hx₂ := R.singleton x
  change ¬ R {x} = 1 at hx₁
  change ¬ R (insert x (A ∩ R.live)) = R (A ∩ R.live) at hx'
  have := R.mono (subset_insert x (A ∩ R.live))
  omega

lemma live_rank : R R.live = R univ := by
  simpa using R.live_inter_rank univ

lemma pair_cl_iff (hx : x ∈ R.live) (hy : y ∈ R.live) :
    R {x,y} = 2 ↔ R.cl {x} ≠ R.cl {y} := by
  rw [R.ind_pair_iff, show R {x} = 1 from hx]
  simp only [true_and]
  apply not_congr
  constructor
  · intro h
    change R {y,x} = R {x} at h
    rw [pair_comm y x] at h
    have h' := R.cl_eq (show {x} ⊆ ({x,y} : Set α) by simp) h.symm
    have h'' := R.cl_eq (show {y} ⊆ ({x,y} : Set α) by simp)
       (show R {y} = R {x,y} by rw [h, show R {x} = 1 from hx, show R {y} = 1 from hy])
    exact h'.trans h''.symm
  · intro h
    rw [h]
    exact R.subset_cl _ (mem_singleton y)

lemma cl_congr (h : x ∈ R.live) (h' : y ∈ R.live) (hxy : R {x,y} ≠ 2) :
    R.cl {x} = R.cl {y} :=
  not_not.mp (fun hne ↦ hxy ((R.pair_cl_iff h h').mpr hne))

omit [Finite α] in
lemma pair_live (h : R {x,y} = 2) : x ∈ R.live ∧ y ∈ R.live := by
  exact ⟨(R.ind_pair_iff.mp h).1, (R.ind_pair_iff.mp ((pair_comm x y) ▸ h)).1⟩

lemma rank_one_of_const_cl (x : α)
    (hc : ∀ y ∈ X, y ∈ R.live → R.cl {y} = R.cl {x}) : R X ≤ 1 := by
  rw [← R.live_inter_rank X]
  have h : X ∩ R.live ⊆ R.cl {x} := by
    rintro y ⟨hy,hy'⟩
    rw [← hc y hy hy']
    exact R.subset_cl _ (mem_singleton _)
  have hh := R.mono h
  rw [R.cl_rank] at hh
  exact hh.trans (R.singleton x)

lemma rank_one_of_nonedge (hy : y ∈ R.live)
    (h : ∀ x ∈ X, R {x,y} ≠ 2) : R X ≤ 1 :=
  R.rank_one_of_const_cl y (fun x hx hx' ↦ R.cl_congr hx' hy (h x hx))

lemma rank_one_of_nonedge_right (hx : x ∈ R.live)
    (h : ∀ y ∈ Y, R {x,y} ≠ 2) : R Y ≤ 1 :=
  R.rank_one_of_nonedge hx (fun y hy ↦ by rw [pair_comm]; exact h y hy)

lemma rank_pos_of_live (hx : x ∈ X) (hl : x ∈ R.live) : 0 < R X :=
  R.rank_pos_iff.mpr ⟨x,hx,hl⟩

omit [Finite α] in
lemma over_zero_iff_rank (A B : Set α) : (R.over A) B = 0 ↔ R (A ∪ B) = R A := by
  have := R.over_add A B
  omega

lemma cl_sub_iff (A B : Set α) : B ⊆ R.cl A ↔ R (A ∪ B) = R A :=
  R.over_zero_iff.symm.trans (R.over_zero_iff_rank A B)

lemma over_eq_of_cl {A B : Set α} (hAB : B ⊆ R.cl A) (hBA : A ⊆ R.cl B) :
    R.over A = R.over B := by
  have h₁ := (R.cl_sub_iff A B).mp hAB
  have h₂ := (R.cl_sub_iff B A).mp hBA
  rw [union_comm] at h₂
  have he : (R.over A).val = (R.over B).val := by
    funext X
    have h₃ := R.extend_eq (show A ⊆ A ∪ B from subset_union_left) h₁.symm X
    have h₄ := R.extend_eq (show B ⊆ A ∪ B from subset_union_right) h₂.symm X
    have h₅ := R.over_add A X
    have h₆ := R.over_add B X
    omega
  cases ha : R.over A
  cases hb : R.over B
  rw [ha,hb] at he
  simp only at he
  congr

omit [Finite α] in
lemma over_empty : R.over ∅ = R := by
  have he : (R.over ∅).val = R.val := by
    funext X
    simpa only [R.empty, add_zero, empty_union] using R.over_add ∅ X
  cases ha : R.over ∅
  rw [ha] at he
  cases R
  simp only at he
  congr

omit [Finite α] in
lemma over_nested (h : A ⊆ B) : (R.over A).over B = R.over B := by
  rw [R.over_over, union_eq_self_of_subset_left h]

omit [Finite α] in
lemma base_ncard (h : R.Base A) : A.ncard = R univ := h.2.symm.trans h.1

omit [Finite α] in
lemma base_of_span (h : R A = R univ) (hc : A.ncard ≤ R univ) : R.Base A := by
  exact ⟨h,le_antisymm (R.cap A) (hc.trans h.ge)⟩

/-- The rank function of a finite-ground-type mathlib matroid. -/
def ofMat (M : Matroid α) : Rank α where
  val A := (M.eRk A).toNat
  mono := by
    intro A B h
    exact ENat.toNat_le_toNat (M.eRk_mono h) ((M.isRkFinite_set B).eRk_lt_top.ne)
  cap A := by
    apply ENat.coe_le_coe.mp
    rw [ENat.coe_toNat ((M.isRkFinite_set A).eRk_lt_top.ne), (Set.toFinite A).cast_ncard_eq]
    exact M.eRk_le_encard _
  sub A B := by
    apply ENat.coe_le_coe.mp
    rw [Nat.cast_add, Nat.cast_add]
    simp_rw [ENat.coe_toNat ((M.isRkFinite_set _).eRk_lt_top.ne)]
    exact M.eRk_inter_add_eRk_union_le _ _

lemma ofMat_cast (M : Matroid α) (A : Set α) : ((ofMat M A : ℕ) : ℕ∞) = M.eRk A :=
  ENat.coe_toNat ((M.isRkFinite_set A).eRk_lt_top.ne)

lemma ofMat_base (M : Matroid α) (A : Set α) : (ofMat M).Base A ↔ M.IsBase A := by
  constructor
  · intro h
    have hi : M.Indep A := by
      apply (Matroid.indep_iff_eRk_eq_encard_of_finite (Set.toFinite A)).mpr
      rw [← ofMat_cast, h.2, (Set.toFinite A).cast_ncard_eq]
    exact hi.isBase_of_eRk_ge (Set.toFinite A) (by
      rw [← M.eRk_univ_eq, ← ofMat_cast, ← ofMat_cast, h.1])
  · intro h
    constructor
    · change (M.eRk A).toNat = (M.eRk univ).toNat
      rw [h.eRk_eq_eRank, M.eRk_univ_eq]
    · apply ENat.coe_inj.mp
      rw [ofMat_cast, (Set.toFinite A).cast_ncard_eq, h.indep.eRk_eq_encard]

end Rank
end Rota.Delta
