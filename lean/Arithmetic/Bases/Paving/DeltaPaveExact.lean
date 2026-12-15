import Arithmetic.Bases.Paving.DeltaPaveOrbit

/-!
# Transversal hyperplanes containing no further known labels

For any common external set, the possible column words satisfy a distance bound.
-/
noncomputable section
open scoped Classical
open Set Function
namespace Rota.Delta.Pave

def Exact {α ι : Type*} (R : Rank α) (B : ι → Set α) : Prop :=
  ∀ f : ι → α, (∀ i, f i ∈ B i) → ∀ i, ∀ x ∈ B i, x ∈ R.cl (range f) → x = f i

abbrev word {α ι : Type*} {n : ℕ} (A : ι → Fin n → α) (j : Fin n) : ι → α :=
  fun i ↦ A i j

def share {α ι : Type*} {n : ℕ} (R : Rank α) (A : ι → Fin n → α)
    (J : Set (Fin n)) (S : Set α) : Prop := ∀ j ∈ J, S ⊆ hyper R A j

def fiber {α ι : Type*} {n : ℕ} (R : Rank α) (B : ι → Set α)
    (D : Set ι) (L J : Set (Fin n)) (A₀ : ι → Fin n → α) (S : Set α) :=
  {A ∈ orbit B D L A₀ | share R A J S}

variable {α ι : Type*} [Fintype α] [Fintype ι] {n : ℕ}
    {B : ι → Set α} {R : Rank α} {A A' A₀ : ι → Fin n → α}
    {I D : Set ι} {L J Q : Set (Fin n)} {a b c j l : Fin n} {S : Set α}
    {s k : ℕ}

namespace Exact
variable (E : Exact R B)
include E

omit [Fintype α] [Fintype ι] in
lemma equal (hA : Proper B A) (hA' : Proper B A') (he : hyper R A j = hyper R A' l) :
    word A j = word A' l := by
  funext i
  exact E _ (fun i ↦ hA'.mem i l) i _ (hA.mem i j)
    (show A i j ∈ hyper R A' l by rw [← he]; exact col_sub _ _ _ (column_mem _ _ _))

omit [Fintype α] [Fintype ι] in
lemma external (hA : Proper B A) (hab : a ≠ b) (hS : S ⊆ hyper R A a ∩ hyper R A b) :
    Disjoint S (⋃ i, B i) := by
  rw [disjoint_left]
  intro x hx hu
  obtain ⟨i,hi⟩ := mem_iUnion.mp hu
  have ha := E (word A a) (fun i ↦ hA.mem i a) i x hi (hS hx).1
  have hb := E (word A b) (fun i ↦ hA.mem i b) i x hi (hS hx).2
  exact hab (hA.inj i (ha.symm.trans hb))

omit [Fintype α] in
lemma distinct (X : Input R B n) (hn : 2 ≤ n) (hA : Proper B A) :
    Injective (hyper R A) := by
  have h : 0 < Fintype.card ι := by have := X.rows; omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp h
  exact fun _ _ he ↦ hA.inj i (congrFun (E.equal hA hA he) i)

lemma distance (X : Input R B n) (hA : Proper B A) (hA' : Proper B A')
    (he : Disjoint S (⋃ i, B i))
    (h : S ⊆ hyper R A j) (h' : S ⊆ hyper R A' l)
    (hne : word A j ≠ word A' l) :
    S.ncard + {i | word A j i = word A' l i}.ncard + 2 ≤ n := by
  let T := {i | word A j i = word A' l i}
  have hs : S ∪ word A j '' T ⊆ hyper R A j ∩ hyper R A' l := by
    rintro x (hx|⟨i,hi,rfl⟩)
    · exact ⟨h hx,h' hx⟩
    refine ⟨col_sub _ _ _ (column_mem _ i _),?_⟩
    rw [show word A j i = word A' l i from hi]
    exact col_sub _ _ _ (column_mem _ i _)
  have hv : word A j '' T ⊆ ⋃ i, B i := by
    rintro _ ⟨i,_,rfl⟩
    exact mem_iUnion.mpr ⟨i,hA.mem i j⟩
  have hc := ncard_le_ncard hs
  rw [ncard_union_eq (he.mono_right hv),ncard_image_of_injective _ (hA.col j)] at hc
  exact (Nat.add_le_add_right hc _).trans (X.inter (X.wall hA j) (X.wall hA' l)
    (fun he ↦ hne (E.equal hA hA' he)))

lemma determine (X : Input R B n) (hA : Proper B A) (hA' : Proper B A')
    (he : Disjoint S (⋃ i, B i))
    (h : S ⊆ hyper R A j) (h' : S ⊆ hyper R A' j)
    (hd : D.ncard ≤ S.ncard) (ho : Off D L A A') : word A j = word A' j := by
  by_contra hn
  have hu : univ \ D ⊆ {i | word A j i = word A' j i} := fun i hi ↦ ho _ _ (.inl hi.2)
  have hh := ncard_le_ncard hu
  rw [ncard_diff (subset_univ _),ncard_univ,Nat.card_eq_fintype_card] at hh
  have := E.distance X hA hA' he h h' hn
  have := X.rows
  omega

lemma fiber_card (X : Input R B n) (H : Apart B) (he : Disjoint S (⋃ i, B i))
    (hd : D.ncard ≤ S.ncard) (L J : Set (Fin n)) (A₀ : ι → Fin n → α) :
    (fiber R B D L J A₀ S).ncard ≤ (n - J.ncard).factorial ^ D.ncard := by
  have hc : (univ \ J).ncard = n - J.ncard := by
    rw [ncard_diff (subset_univ _),ncard_univ,Nat.card_fin]
  rw [← hc]
  refine H.orbit_upper D _ (fun _ h ↦ h.1.1) ?_
  intro A hA A' hA'
  have ho := hA.1.2.symm.trans hA'.1.2
  rintro i j (hi|hj)
  · exact ho _ _ (.inl hi)
  have hh : j ∈ J := by_contra fun h ↦ hj ⟨mem_univ _,h⟩
  exact congrFun (E.determine X hA.1.1 hA'.1.1 he (hA.2 j hh) (hA'.2 j hh) hd ho) i

end Exact
end Rota.Delta.Pave
