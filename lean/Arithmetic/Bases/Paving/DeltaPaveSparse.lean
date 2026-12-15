import Arithmetic.Bases.Paving.DeltaPaveDisjoint

/-!
# A single-swap theorem for sparse paving matroids

For pairwise disjoint given bases, every initial placement works universally
or can be made to do so by one transposition within one row.
-/
noncomputable section
open scoped Classical
open Set Function
namespace Rota.Delta.Pave

def Sparse {α : Type*} (R : Rank α) (n : ℕ) : Prop :=
  ∀ F, Wall R n F → F.ncard ≤ n

variable {α ι : Type*} [Fintype α] [Fintype ι] {n : ℕ}
    {R : Rank α} {B : ι → Set α} {A : ι → Fin n → α}
    {F G S : Set α} {i : ι} {j l : Fin n}
variable {x y : α} {v : ι × Fin n}

namespace Sparse
variable (H : Sparse R n) (X : Input R B n) (D : Apart B) (hA : Proper B A)
include H X hA

lemma excess (j : Fin n) : (hyper R A j \ column A j).ncard ≤ 1 := by
  rw [ncard_diff (col_sub _ _ _)]
  have := H _ (X.wall hA j)
  have := X.card_col hA j
  omega

lemma extra {j : Fin n} (hx : x ∈ hyper R A j \ column A j)
    (hy : y ∈ hyper R A j \ column A j) : x = y :=
  (ncard_le_one_iff (Set.toFinite _)).mp (H.excess X hA j) hx hy

include D

lemma distinct (hn : 4 ≤ n) : Injective (hyper R A) := by
  intro j l he
  by_contra hj
  have hs : column A j ⊆ hyper R A l \ column A l := by
    rw [← he]
    exact subset_diff.mpr ⟨col_sub _ _ _,D.diff hA hj⟩
  have := (ncard_le_ncard hs).trans (H.excess X hA l)
  have := X.card_col hA j
  omega

lemma obstruction (hn : 4 ≤ n) (hb : ¬ Ready R A) : ∃ x, ∀ j, x ∈ hyper R A j := by
  obtain ⟨J,S,hj,hs,hJ,hf⟩ := X.obstruction hA (H.distinct X D hA hn) hb
  have he : S.ncard ≤ 1 := by
    by_contra! hh
    obtain ⟨x,hx,y,hy,hxy⟩ := two_members hh
    let T (x : α) := {j | x ∈ column A j}
    have ht (x : α) : (T x).ncard ≤ 1 :=
      (ncard_le_one_iff (Set.toFinite _)).mpr fun he hf ↦ D.separate hA he hf
    have hu : J ⊆ T x ∪ T y := by
      intro j hh
      by_cases h : x ∈ column A j
      · exact .inl h
      refine .inr ?_
      by_contra h'
      exact hxy (H.extra X hA ⟨hJ j hh hx,h⟩ ⟨hJ j hh hy,h'⟩)
    have := (ncard_le_ncard hu).trans ((ncard_union_le _ _).trans
      (Nat.add_le_add (ht x) (ht y)))
    omega
  obtain ⟨x,hx⟩ := hs
  have hu : J = univ := eq_of_subset_of_ncard_le (subset_univ _) (by
    rw [ncard_univ,Nat.card_fin]; omega)
  exact ⟨x,fun j ↦ hJ j (hu.symm ▸ mem_univ _) hx⟩

lemma only {k m : Fin n} (hkm : k ≠ m)
    (hk : x ∈ hyper R A k \ column A k) (hm : x ∈ hyper R A m \ column A m)
    (hy : y ∈ hyper R A k ∩ hyper R A m) : x = y := by
  by_contra h
  have hyk : y ∈ column A k := by_contra fun h' ↦ h (H.extra X hA hk ⟨hy.1,h'⟩)
  have hym : y ∈ column A m := by_contra fun h' ↦ h (H.extra X hA hm ⟨hy.2,h'⟩)
  exact hkm (D.separate hA hyk hym)

omit D in
lemma eject {L : Set (ι × Fin n)} (ho : Valid L A j v)
    (hx : x ∈ hyper R A j \ column A j) (hne : A v.1 v.2 ≠ x) :
    x ∉ hyper R (turn j v A) j := by
  intro ht
  have hf := X.predict_turn hA hx v
  let A' := turn j v A
  have hh : insert x ((fun r ↦ A' r j) '' (univ \ {v.1})) ⊆ hyper R A' j :=
    insert_subset ht ((image_subset_range _ _).trans (col_sub _ _ _))
  have hu : hyper R A j ⊆ hyper R A' j := by
    rw [← hf,predict]
    exact (R.cl_mono hh).trans (X.wall (ho.proper hA) j).1.subset
  have he : hyper R A j = hyper R A' j := by
    have := (X.wall hA j).2
    have h' : R (hyper R A' j) + 1 = n := (X.wall (ho.proper hA) j).2
    exact (X.wall hA j).1.symm.trans ((R.cl_eq hu (by omega)).trans
      (X.wall (ho.proper hA) j).1)
  have hy : A v.1 v.2 ∈ hyper R A j := by
    rw [he,← turn_src A v j]
    exact col_sub _ _ _ (column_mem _ _ _)
  exact hne (H.extra X hA ⟨hy,ho.2.2.2⟩ hx)

lemma repair (hn : 4 ≤ n) (hb : ¬ Ready R A) :
    ∃ (j : Fin n) (v : ι × Fin n), Proper B (turn j v A) ∧ Ready R (turn j v A) := by
  obtain ⟨x,hx⟩ := H.obstruction X D hA hn hb
  let T := {j | x ∈ column A j}
  have ht : T.ncard ≤ 1 :=
    (ncard_le_one_iff (Set.toFinite _)).mpr fun he hf ↦ D.separate hA he hf
  let J := univ \ T
  have hj : 3 ≤ J.ncard := by
    rw [show J = univ \ T from rfl,ncard_diff (subset_univ _),ncard_univ,Nat.card_fin]
    omega
  obtain ⟨j,hj'⟩ := nonempty_of_ncard_ne_zero (by omega : J.ncard ≠ 0)
  have := ncard_diff_singleton_add_one hj'
  obtain ⟨k,hk,m,hm,hkm⟩ := two_members (by omega : 2 ≤ (J \ {j}).ncard)
  obtain ⟨l,_,hl⟩ := exists_mem_notMem_of_ncard_lt_ncard
    (show ({j,k,m} : Set (Fin n)).ncard < (univ : Set (Fin n)).ncard by
      rw [ncard_univ,Nat.card_fin]
      have := ncard_insert_le j ({k,m} : Set (Fin n))
      have := pair_card k m
      omega)
  obtain ⟨i,hi⟩ := D.outside (by have := X.rows; omega) x
  have ho : Valid ∅ A j (i,l) := by
    have hlj : l ≠ j := fun e ↦ hl (.inl e)
    exact ⟨notMem_empty _,notMem_empty _,
      fun h ↦ hlj (D.locate hA h).symm,fun h ↦ hlj (D.locate hA h)⟩
  refine ⟨j,(i,l),ho.proper hA,?_⟩
  by_contra hh
  obtain ⟨y,hy⟩ := H.obstruction X D (ho.proper hA) hn hh
  have hey : x = y := by
    refine H.only X D hA hkm ⟨hx k,hk.1.2⟩ ⟨hx m,hm.1.2⟩ ?_
    have h₁ := hy k
    have h₂ := hy m
    rw [hyper,turn_col (v:=(i,l)) A (show k ≠ j from hk.2) (fun e ↦ hl (.inr (.inl e.symm)))] at h₁
    rw [hyper,turn_col (v:=(i,l)) A (show m ≠ j from hm.2) (fun e ↦ hl (.inr (.inr e.symm)))] at h₂
    exact ⟨h₁,h₂⟩
  subst y
  exact H.eject X hA ho ⟨hx j,hj'.2⟩ (fun e ↦ hi (e ▸ hA.mem i l)) (hy j)

end Sparse

section Ambient
omit [Fintype α]

variable {M : Matroid α}

def Short (M : Matroid α) (n : ℕ) : Prop :=
  ∀ F ⊆ M.E, M.eRk F < ↑n → F.encard ≤ ↑n

lemma Short.sparse (h : Short M n) {V : Set α} [Finite V] (hg : V ⊆ M.E) :
    Sparse (Rank.supported M V) n := by
  intro F hF
  have hh : Subtype.val '' F ⊆ M.E := by rintro _ ⟨x,_,rfl⟩; exact hg x.property
  have hs := h _ hh (by
    rw [← Rank.supported_cast,ENat.coe_lt_coe]; have := hF.2; omega)
  rwa [← ((Set.toFinite _).image _).cast_ncard_eq,
    ncard_image_of_injective _ Subtype.val_injective,ENat.coe_le_coe] at hs

/-- Start with any arrangement of the rows. At most one transposition
within one row is needed to make the arrangement work for every final basis. -/
theorem sparse_repair (hr : M.eRank = ↑n) (hp : Paving M n) (hs : Short M n)
    (hn : 4 ≤ n) (hrows : Fintype.card ι + 1 = n) (hb : ∀ i, M.IsBase (B i))
    (D : Apart B) (hA : ∀ i, BijOn (A i) univ (B i)) :
    ∃ A' : ι → Fin n → α, (∀ i, BijOn (A' i) univ (B i)) ∧
      (A' = A ∨ ∃ j v, A' = turn j v A) ∧
      ∀ Y, M.IsBase Y → ∃ y : Fin n → α, BijOn y univ Y ∧
        ∀ j, M.IsBase (insert (y j) (column A' j)) := by
  let P := fun A' ↦ A' = A ∨ ∃ j v, A' = turn j v A
  suffices ∃ A' : ι → Fin n → α, (∀ i, BijOn (A' i) univ (B i)) ∧
      P A' ∧ LastBalanced M (column A') by
    obtain ⟨A',hA',hP,h⟩ := this
    exact ⟨A',hA',hP,fun _ ↦ h.complete hr⟩
  apply finite_lift_with P hr hp hrows hb
  intro V _ hg hV X
  let C (i : ι) (j : Fin n) : V := ⟨A i j,hV i ((hA i).mapsTo (mem_univ _))⟩
  have hC : Proper (fun i ↦ Subtype.val ⁻¹' B i) C := by
    apply (D.preimage _).proper
    intro i
    refine ⟨fun j _ ↦ (hA i).mapsTo (mem_univ j),fun j hj k hk h ↦
      (hA i).injOn hj hk (congrArg Subtype.val h),?_⟩
    intro x hx
    obtain ⟨j,hj,he⟩ := (hA i).surjOn hx
    exact ⟨j,hj,Subtype.ext he⟩
  by_cases hh : Ready (Rank.supported M V) C
  · exact ⟨C,hC,hh,.inl rfl⟩
  obtain ⟨j,v,hT,ht⟩ := (hs.sparse hg).repair X (D.preimage _) hC hn hh
  refine ⟨_,hT,ht,.inr ⟨j,v,?_⟩⟩
  funext i k
  by_cases he : i = v.1 <;> simp [turn,C,he]

theorem universal_sparse (hr : M.eRank = ↑n) (hp : Paving M n) (hs : Short M n)
    (hn : 4 ≤ n) (hrows : Fintype.card ι + 1 = n) (hb : ∀ i, M.IsBase (B i))
    (D : Apart B) : Universal M B n := by
  refine lift hr hp hrows hb ?_
  intro V _ hg _ X
  obtain ⟨A,hA⟩ := (D.preimage _).perm X
  by_cases hh : Ready (Rank.supported M V) A
  · exact ⟨A,hA,hh⟩
  obtain ⟨_,_,hT,ht⟩ := (hs.sparse hg).repair X (D.preimage _) hA hn hh
  exact ⟨_,hT,ht⟩

end Ambient
end Rota.Delta.Pave
