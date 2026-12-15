import Arithmetic.Bases.Paving.DeltaPaveHeavy

/-! Within-row swaps preserving distinctness and locked cells. -/
noncomputable section
open scoped Classical
open Set Function
namespace Rota.Delta.Pave
variable {α ι : Type*} {n : ℕ} {B : ι → Set α} {A A' : ι → Fin n → α}
    {F : Set α} {i : ι} {j l k : Fin n} {v : ι × Fin n} {L : Set (ι × Fin n)}

/-- The move code names the row and the destination. -/
def turn (j : Fin n) (v : ι × Fin n) (A : ι → Fin n → α) (i : ι) (k : Fin n) :=
  if i = v.1 then A i (Equiv.swap j v.2 k) else A i k

def Valid (L : Set (ι × Fin n)) (A : ι → Fin n → α) (j : Fin n) (v : ι × Fin n) : Prop :=
  (v.1,j) ∉ L ∧ v ∉ L ∧ A v.1 j ∉ column A v.2 ∧ A v.1 v.2 ∉ column A j

def Same (L : Set (ι × Fin n)) (A A' : ι → Fin n → α) : Prop :=
  ∀ i j, (i,j) ∈ L → A i j = A' i j

def rowsLocked (L : Set (ι × Fin n)) (j : Fin n) := {i | (i,j) ∈ L}

def colsLocked (L : Set (ι × Fin n)) (i : ι) := {j | (i,j) ∈ L}

def Thin (L : Set (ι × Fin n)) : Prop := ∀ j, (rowsLocked L j).ncard ≤ 2*10^12

lemma turn_back (j : Fin n) (v : ι × Fin n) : Involutive (turn (α:=α) j v) := by
  intro A
  funext i l
  by_cases h : i = v.1 <;> simp [turn,h]

lemma turn_src (A : ι → Fin n → α) (v : ι × Fin n) (j : Fin n) :
    turn j v A v.1 j = A v.1 v.2 := by simp [turn]

lemma turn_dst (A : ι → Fin n → α) (v : ι × Fin n) (j : Fin n) :
    turn j v A v.1 v.2 = A v.1 j := by simp [turn]

lemma turn_row (A : ι → Fin n → α) (j k : Fin n) (hi : i ≠ v.1) :
    turn j v A i k = A i k := by simp [turn,hi]

lemma turn_out (A : ι → Fin n → α) (i : ι) (hj : k ≠ j) (hl : k ≠ v.2) :
    turn j v A i k = A i k := by simp [turn,Equiv.swap_apply_of_ne_of_ne hj hl]

lemma turn_col (A : ι → Fin n → α) (hj : k ≠ j) (hl : k ≠ v.2) :
    column (turn j v A) k = column A k := by
  have he : (fun i ↦ turn j v A i k) = (fun i ↦ A i k) := funext fun i ↦ turn_out A i hj hl
  exact congrArg range he

lemma Valid.same (h : Valid L A j v) : Same L A (turn j v A) := by
  intro i k hk
  by_cases hi : i = v.1
  · subst i
    have hj : k ≠ j := fun e ↦ h.1 (e ▸ hk)
    have hl : k ≠ v.2 := by intro e; subst k; exact h.2.1 hk
    exact (turn_out A _ hj hl).symm
  exact (turn_row A _ _ hi).symm

lemma Valid.proper (h : Valid L A j v) (P : Proper B A) : Proper B (turn j v A) := by
  constructor
  · intro i
    by_cases hi : i = v.1
    · let e := Equiv.swap j v.2
      have he : BijOn e univ univ :=
        ⟨fun _ _ ↦ mem_univ _,e.injective.injOn,
          fun x _ ↦ ⟨e.symm x,mem_univ _,e.apply_symm_apply x⟩⟩
      have hh : turn j v A i = A i ∘ e := by ext; simp [turn,hi,e]
      rw [hh]
      exact (P.row i).comp he
    have hh : turn j v A i = A i := funext fun k ↦ turn_row A j k hi
    rw [hh]
    exact P.row i
  · intro k
    have he (p : ι) (hp : p ≠ v.1) : turn j v A v.1 k ≠ turn j v A p k := by
      rw [turn_row A _ _ hp]
      by_cases hj : k = j
      · subst k
        rw [turn_src]
        exact fun e ↦ h.2.2.2 ⟨p,e.symm⟩
      by_cases hl : k = v.2
      · subst k
        rw [turn_dst]
        exact fun e ↦ h.2.2.1 ⟨p,e.symm⟩
      rw [turn_out A _ hj hl]
      exact fun e ↦ hp ((P.col k) e).symm
    intro a b hab
    change turn j v A a k = turn j v A b k at hab
    by_cases ha : a = v.1
    · subst a
      by_contra h
      exact he b (Ne.symm h) hab
    by_cases hb : b = v.1
    · subst b
      exact (he a ha hab.symm).elim
    rw [turn_row A _ _ ha,turn_row A _ _ hb] at hab
    exact P.col k hab

lemma turn_loss [Fintype α] (A : ι → Fin n → α) (j : Fin n) (v : ι × Fin n) (F : Set α) :
    (column A j ∩ F).ncard ≤ (column (turn j v A) j ∩ F).ncard + 1 := by
  have hs : column A j ∩ F ⊆ insert (A v.1 j) (column (turn j v A) j ∩ F) := by
    rintro _ ⟨⟨i,rfl⟩,hf⟩
    by_cases hi : i = v.1
    · exact .inl (congrArg (fun i ↦ A i j) hi)
    exact .inr ⟨⟨i,turn_row A _ _ hi⟩,hf⟩
  exact (ncard_le_ncard hs).trans (ncard_insert_le _ _)

variable [Fintype ι]

lemma Thin.total (h : Thin L) : L.ncard ≤ n * (2*10^12) := by
  rw [count_prod']
  simpa only [Fintype.card_fin] using few (f:=fun j ↦ (rowsLocked L j).ncard) h

lemma Light.frequency (L : Light B n) (P : Proper B A) (x : α) :
    {j | x ∈ column A j}.ncard ≤ n/10^26 := by
  let T : Set (ι × Fin n) := {u | A u.1 u.2 = x}
  have hh : {j | x ∈ column A j} ⊆ Prod.snd '' T := by
    rintro j ⟨i,hi⟩
    exact ⟨(i,j),hi,rfl⟩
  refine (ncard_le_ncard hh).trans ((ncard_image_le (s:=T) (f:=Prod.snd)).trans ?_)
  refine le_trans ?_ (L.rare x)
  refine ncard_le_ncard_of_injOn Prod.fst ?_ ?_
  · rintro ⟨i,j⟩ he
    change A i j = x at he
    exact he ▸ P.mem i j
  rintro ⟨i,j⟩ he ⟨k,l⟩ hf hk
  change i = k at hk
  subst k
  exact Prod.ext rfl (P.inj i ((show A i j = x from he).trans hf.symm))

end Rota.Delta.Pave
