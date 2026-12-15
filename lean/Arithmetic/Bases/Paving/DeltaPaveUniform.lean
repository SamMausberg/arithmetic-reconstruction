import Arithmetic.Bases.Paving.DeltaPaveFive
import Arithmetic.Bases.Paving.DeltaPaveThree

/-!
# A universal final row for a uniform initial restriction

The initial restriction may more generally have the property that every
transversal extends to a basis by adjoining any further known label.
At rank six and above, only three of the known rows need be movable.
-/
noncomputable section
open scoped Classical
open Set Function
namespace Rota.Delta.Pave

variable {α ι : Type*} {n : ℕ} {M : Matroid α} {B : ι → Set α}
    {A : ι → Fin n → α} {V : Set α} {I : Set ι}

def Transverse (M : Matroid α) (B : ι → Set α) : Prop :=
  ∀ f : ι → α, (∀ i, f i ∈ B i) → ∀ i, ∀ x ∈ B i, x ≠ f i →
    M.IsBase (insert x (range f))

def Uniform (M : Matroid α) (B : ι → Set α) (n : ℕ) : Prop :=
  ∀ S ⊆ ⋃ i, B i, S.encard = ↑n → M.IsBase S

variable [Fintype ι]

lemma Uniform.transverse (h : Uniform M B n)
    (hrows : Fintype.card ι + 1 = n) (D : Apart B) : Transverse M B := by
  intro f hf i x hx hne
  have hi : Injective f := fun a b he ↦ D.same (hf a) (he.symm ▸ hf b)
  have ho : x ∉ range f := by
    rintro ⟨j,hj⟩
    have he := D.same hx (show x ∈ B j from hj ▸ hf j)
    exact hne (hj.symm.trans (congrArg f he.symm))
  refine h _ (insert_subset (mem_iUnion.mpr ⟨i,hx⟩) ?_) ?_
  · rintro _ ⟨j,rfl⟩
    exact mem_iUnion.mpr ⟨j,hf j⟩
  rw [← ((finite_range f).insert _).cast_ncard_eq,
    ncard_insert_of_notMem ho (finite_range _),ncard_range_of_injective hi,
    Nat.card_eq_fintype_card,hrows]

lemma Transverse.exact (h : Transverse M B) (hr : M.eRank = ↑n) [Finite V]
    (X : Input (Rank.supported M V) (fun i ↦ Subtype.val ⁻¹' B i) n) :
    Exact (Rank.supported M V) (fun i ↦ Subtype.val ⁻¹' B i) := by
  intro f hf i x hx he
  by_contra hne
  have hb := (h (Subtype.val ∘ f) hf i x.val hx (fun e ↦ hne (Subtype.ext e))).eRk_eq_eRank
  rw [range_comp,← image_insert_eq,← Rank.supported_cast,hr,ENat.coe_inj] at hb
  have hc : Rank.supported M V (range f) ≤ Fintype.card ι := by
    refine ((Rank.supported M V).cap _).trans ?_
    rw [← image_univ]
    exact (ncard_image_le (s:=univ) (f:=f)).trans_eq (by rw [ncard_univ,Nat.card_eq_fintype_card])
  rw [show Rank.supported M V (insert x (range f)) = Rank.supported M V (range f) from he] at hb
  have := X.rows
  omega

/-- Every given placement outside the chosen three rows may be retained.
Any larger set of movable rows is allowed. -/
theorem prescribe (hr : M.eRank = ↑n) (hp : Paving M n) (ht : Transverse M B)
    (hn : 6 ≤ n) (hrows : Fintype.card ι + 1 = n) (hb : ∀ i, M.IsBase (B i))
    (D : Apart B) (hi : 3 ≤ I.ncard) (hA : ∀ i, BijOn (A i) univ (B i)) :
    ∃ A' : ι → Fin n → α, (∀ i, BijOn (A' i) univ (B i)) ∧
      (∀ i ∉ I, A' i = A i) ∧
      ∀ Y, M.IsBase Y → ∃ y : Fin n → α, BijOn y univ Y ∧
        ∀ j, M.IsBase (insert (y j) (column A' j)) := by
  let P := fun A' : ι → Fin n → α ↦ ∀ i ∉ I, A' i = A i
  suffices ∃ A' : ι → Fin n → α, (∀ i, BijOn (A' i) univ (B i)) ∧
      P A' ∧ LastBalanced M (column A') by
    obtain ⟨A',hA',hP,h⟩ := this
    exact ⟨A',hA',hP,fun _ ↦ h.complete hr⟩
  apply finite_lift_with P hr hp hrows hb
  intro V _ _ hV X
  let C (i : ι) (j : Fin n) : V := ⟨A i j,hV i ((hA i).mapsTo (mem_univ _))⟩
  have hC : Proper (fun i ↦ Subtype.val ⁻¹' B i) C := by
    apply (D.preimage _).proper
    intro i
    refine ⟨fun j _ ↦ (hA i).mapsTo (mem_univ j),fun j hj k hk h ↦
      (hA i).injOn hj hk (congrArg Subtype.val h),?_⟩
    intro x hx
    obtain ⟨j,hj,he⟩ := (hA i).surjOn hx
    exact ⟨j,hj,Subtype.ext he⟩
  have G : Play (Rank.supported M V) (fun i ↦ Subtype.val ⁻¹' B i) C :=
    ⟨X,D.preimage _,ht.exact hr X,hC⟩
  obtain ⟨A',hA',h⟩ := G.three hn hi
  exact ⟨A',hA'.1,h,fun i hi ↦ funext fun j ↦ congrArg Subtype.val (hA'.2 i j (.inl hi)).symm⟩

theorem universal_transverse (hr : M.eRank = ↑n) (hp : Paving M n)
    (ht : Transverse M B) (hn : 5 ≤ n) (hrows : Fintype.card ι + 1 = n)
    (hb : ∀ i, M.IsBase (B i)) (D : Apart B) : Universal M B n := by
  refine lift hr hp hrows hb ?_
  intro V _ _ _ X
  obtain ⟨C,hC⟩ := (D.preimage _).perm X
  have G : Play (Rank.supported M V) (fun i ↦ Subtype.val ⁻¹' B i) C :=
    ⟨X,D.preimage _,ht.exact hr X,hC⟩
  have hh : ∃ A ∈ arena (fun i ↦ Subtype.val ⁻¹' B i) univ C,
      Ready (Rank.supported M V) A := by
    by_cases h : n = 5
    · exact G.five h (by rw [ncard_univ,Nat.card_eq_fintype_card]; omega)
    exact G.three (by omega) (by rw [ncard_univ,Nat.card_eq_fintype_card]; omega)
  obtain ⟨A,hA,h⟩ := hh
  exact ⟨A,hA.1,h⟩

theorem universal_uniform (hr : M.eRank = ↑n) (hp : Paving M n)
    (hu : Uniform M B n) (hn : 5 ≤ n) (hrows : Fintype.card ι + 1 = n)
    (hb : ∀ i, M.IsBase (B i)) (D : Apart B) : Universal M B n :=
  universal_transverse hr hp (hu.transverse hrows D) hn hrows hb D

end Rota.Delta.Pave
