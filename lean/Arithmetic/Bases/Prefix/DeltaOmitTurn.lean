import Arithmetic.Bases.Paving.DeltaPaveBasics

/-! Exchange endpoints of alternating paths between two columns. -/
noncomputable section
open scoped Classical
open Set Function Rota.Delta.Pave
namespace Rota.Delta.Omit

variable {α ι : Type*} {n : ℕ} {B : ι → Set α} {A A' : ι → Fin n → α}
    {I P Q J : Set (Fin n)} {D D' : Set ι} {j l k : Fin n} {i : ι}
    {S T F G : Set α} {x y : α}

def slab (A : ι → Fin n → α) (j : Fin n) (D : Set ι) :=
  (fun i ↦ A i j) '' D

def front (A : ι → Fin n → α) (j l : Fin n) (D : Set ι) :=
  slab A j D \ slab A l D

def change (A : ι → Fin n → α) (j l : Fin n) (D : Set ι) (i : ι) (k : Fin n) :=
  if i ∈ D then A i (Equiv.swap j l k) else A i k

lemma slab_sub (A : ι → Fin n → α) (j : Fin n) (D : Set ι) :
    slab A j D ⊆ column A j := image_subset_range _ _

lemma entry (hi : i ∈ D) : A i j ∈ slab A j D := ⟨i,hi,rfl⟩

lemma front_sub (A : ι → Fin n → α) (j l : Fin n) (D : Set ι) :
    front A j l D ⊆ column A j := diff_subset.trans (slab_sub _ _ _)

lemma front_union :
    front A j l (D ∪ D') ⊆ front A j l D ∪ front A j l D' := by
  rintro x ⟨hx,hy⟩
  rw [slab,image_union] at hx hy
  rcases hx with h|h
  · exact .inl ⟨h,fun hh ↦ hy (.inl hh)⟩
  exact .inr ⟨h,fun hh ↦ hy (.inr hh)⟩

lemma front_keep (h : x ∈ front A j l D) (ho : x ∉ column A l) (hd : D ⊆ D') :
    x ∈ front A j l D' :=
  ⟨image_mono hd h.1,fun he ↦ ho (slab_sub _ _ _ he)⟩

lemma change_symm (A : ι → Fin n → α) (j l : Fin n) (D : Set ι) :
    change A j l D = change A l j D := by
  funext i k
  rw [change,change,Equiv.swap_comm]

lemma change_out (A : ι → Fin n → α) (D : Set ι) (hj : k ≠ j) (hl : k ≠ l) :
    column (change A j l D) k = column A k := by
  have h (i : ι) : change A j l D i k = A i k := by
    simp [change,Equiv.swap_apply_of_ne_of_ne hj hl]
  exact congrArg range (funext h)

lemma change_column (hA : ∀ k, Injective (fun i ↦ A i k)) (j l : Fin n) (D : Set ι) :
    column (change A j l D) j = column A j \ slab A j D ∪ slab A l D := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    by_cases hi : i ∈ D
    · exact .inr ⟨i,hi,by simp [change,hi]⟩
    simp only [change,if_neg hi]
    refine .inl ⟨column_mem _ _ _,?_⟩
    rintro ⟨r,hr,he⟩
    exact hi (hA j he ▸ hr)
  rintro (⟨⟨i,rfl⟩,hn⟩|⟨i,hi,rfl⟩)
  · have hi : i ∉ D := fun h ↦ hn (entry h)
    exact ⟨i,by simp [change,hi]⟩
  exact ⟨i,by simp [change,hi]⟩

lemma intersection (hA : ∀ k, Injective (fun i ↦ A i k)) (j l : Fin n) (D : Set ι) :
    column (change A j l D) j ∩ column (change A j l D) l ⊆ column A j ∩ column A l := by
  rw [change_column hA,change_symm,change_column hA]
  rintro x ⟨(h|h),(k|k)⟩
  · exact ⟨h.1,k.1⟩
  · exact (h.2 k).elim
  · exact (k.2 h).elim
  exact ⟨slab_sub _ _ _ k,slab_sub _ _ _ h⟩

lemma removed (hA : ∀ k, Injective (fun i ↦ A i k)) (hs : S ⊆ column A j) (l : Fin n) (D : Set ι) :
    S \ column (change A j l D) j = S ∩ front A j l D := by
  rw [change_column hA]
  ext x
  constructor
  · rintro ⟨hx,hn⟩
    exact ⟨hx,by_contra fun h ↦ hn (.inl ⟨hs hx,h⟩),fun h ↦ hn (.inr h)⟩
  rintro ⟨hx,hu,hv⟩
  exact ⟨hx,fun h ↦ h.elim (fun h' ↦ h'.2 hu) hv⟩

lemma change_inj (hA : ∀ k, Injective (fun i ↦ A i k)) (ho : Disjoint (front A l j D) (column A j)) :
    Injective (fun i ↦ change A j l D i j) := by
  have hh (i r : ι) (hi : i ∈ D) (hr : r ∉ D) : A i l ≠ A r j := by
    intro he
    have hf : A r j ∈ front A l j D := by
      refine ⟨⟨i,hi,he⟩,?_⟩
      rintro ⟨k,hk,h⟩
      exact hr (hA j h ▸ hk)
    exact disjoint_left.mp ho hf (column_mem _ _ _)
  intro i r h
  by_cases hi : i ∈ D <;> by_cases hr : r ∈ D <;>
    simp only [change,hi,hr,if_true,if_false,Equiv.swap_apply_left] at h
  · exact hA l h
  · exact (hh i r hi hr h).elim
  · exact (hh r i hr hi h.symm).elim
  exact hA j h

lemma change_proper (hA : Proper B A)
    (hj : Disjoint (front A j l D) (column A l)) (hl : Disjoint (front A l j D) (column A j)) :
    Proper B (change A j l D) := by
  constructor
  · intro i
    by_cases hi : i ∈ D
    · let e := Equiv.swap j l
      have he : BijOn e univ univ :=
        ⟨fun _ _ ↦ mem_univ _,e.injective.injOn,
          fun x _ ↦ ⟨e.symm x,mem_univ _,e.apply_symm_apply x⟩⟩
      rw [show change A j l D i = A i ∘ e from funext fun k ↦ by simp [change,hi,e]]
      exact (hA.row i).comp he
    rw [show change A j l D i = A i from funext fun k ↦ by simp [change,hi]]
    exact hA.row i
  intro k
  by_cases hk : k = j
  · subst k
    exact change_inj hA.col hl
  by_cases hk' : k = l
  · subst k
    rw [change_symm]
    exact change_inj hA.col hj
  simpa only [change,Equiv.swap_apply_of_ne_of_ne hk hk',ite_self] using hA.col k

variable [Fintype ι]

lemma one_path (hA : ∀ k, Injective (fun i ↦ A i k)) (hx : x ∈ column A j \ column A l) :
    ∃ D, front A j l D = {x} ∧ ∃ y ∉ column A j, front A l j D = {y} := by
  let K := {u | ∀ U : Set α, x ∈ U → (∀ i, A i j ∈ U → A i l ∈ U) → u ∈ U}
  let D := {i | A i j ∈ K}
  let U := slab A j D
  let V := slab A l D
  have hv : V ⊆ K := by
    rintro _ ⟨i,hi,rfl⟩ F hf hs
    exact hs i (hi F hf hs)
  have hxk : x ∈ K := fun _ h _ ↦ h
  have hu : U ⊆ insert x V := by
    have ht : insert x V ⊆ K := insert_subset hxk hv
    rintro _ ⟨i,hi,rfl⟩
    exact hi _ (mem_insert _ _) (fun r h ↦ .inr ⟨r,ht h,rfl⟩)
  have hxu : x ∈ U := by
    obtain ⟨i,hi⟩ := hx.1
    change A i j = x at hi
    exact ⟨i,show A i j ∈ K from hi.symm ▸ hxk,hi⟩
  have h₁ : U \ V = {x} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hxu,fun h ↦ hx.2 (slab_sub _ _ _ h)⟩)
    exact fun _ h ↦ (hu h.1).resolve_right h.2
  have ufin : U.Finite := (Set.toFinite _).image _
  have vfin : V.Finite := (Set.toFinite _).image _
  have h₂ : (V \ U).ncard = 1 := by
    have he : U.ncard = V.ncard := (ncard_image_of_injective _ (hA j)).trans
      (ncard_image_of_injective _ (hA l)).symm
    have hh := ncard_diff_add_ncard U V ufin vfin
    have ht := ncard_diff_add_ncard V U vfin ufin
    rw [h₁,ncard_singleton,union_comm] at hh
    omega
  obtain ⟨y,hy⟩ := ncard_eq_one.mp h₂
  refine ⟨D,h₁,y,?_,hy⟩
  have hy' : y ∈ V \ U := hy.symm ▸ mem_singleton y
  rintro ⟨i,hi⟩
  change A i j = y at hi
  exact hy'.2 ⟨i,show A i j ∈ K from hi.symm ▸ hv hy'.1,hi⟩

end Rota.Delta.Omit
