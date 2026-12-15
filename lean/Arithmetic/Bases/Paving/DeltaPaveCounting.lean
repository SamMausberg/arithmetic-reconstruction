import Arithmetic.Bases.Paving.DeltaPaveDisjoint

/-! Elementary counting on finite sets of placements and finite words. -/
noncomputable section
open scoped Classical
open Set Function
namespace Rota.Delta.Pave

variable {τ κ : Type*} [Fintype τ] [Fintype κ]

def subsets (U : Set τ) (s : ℕ) := {S | S ⊆ U ∧ S.ncard = s}

lemma subsets_card (U : Set τ) (s : ℕ) : (subsets U s).ncard = U.ncard.choose s := by
  rw [ncard_eq_toFinset_card' U,← Finset.card_powersetCard,
    ← Set.ncard_coe_finset]
  refine ncard_congr (fun S _ ↦ S.toFinset) ?_ ?_ ?_
  · rintro S ⟨h,hc⟩
    exact Finset.mem_powersetCard.mpr ⟨fun x hx ↦ mem_toFinset.mpr (h (mem_toFinset.mp hx)),
      (ncard_eq_toFinset_card' S).symm.trans hc⟩
  · intro S _ T _ he
    simpa using congrArg (fun U : Finset τ ↦ (U : Set τ)) he
  intro V hv
  obtain ⟨h,hc⟩ := Finset.mem_powersetCard.mp hv
  refine ⟨(V : Set τ),⟨fun _ hx ↦ mem_toFinset.mp (h hx),by rw [ncard_coe_finset,hc]⟩,?_⟩
  simp

lemma pair_bound (U : Set τ) (f : τ → Set κ) {b : ℕ} (h : ∀ i ∈ U, (f i).ncard ≤ b) :
    {p : τ × κ | p.1 ∈ U ∧ p.2 ∈ f p.1}.ncard ≤ U.ncard * b := by
  rw [count_pairs]
  have hh := Finset.sum_le_sum (s:=U.toFinset) fun i hi ↦ h i (mem_toFinset.mp hi)
  rwa [Finset.sum_const,smul_eq_mul,← ncard_eq_toFinset_card'] at hh

lemma count_cover {S : Set τ} (U : Set κ) (f : κ → Set τ) {b : ℕ}
    (hc : ∀ x ∈ S, ∃ i ∈ U, x ∈ f i) (h : ∀ i ∈ U, (f i).ncard ≤ b) :
    S.ncard ≤ U.ncard * b := by
  refine le_trans ?_ (pair_bound U f h)
  refine le_trans ?_ (ncard_image_le (f:=Prod.snd))
  refine ncard_le_ncard ?_
  intro x hx
  obtain ⟨i,hi,hf⟩ := hc x hx
  exact ⟨(i,x),⟨hi,hf⟩,rfl⟩

lemma count_cover_mul {S : Set τ} (U : Set κ) (f : κ → Set τ) {a b : ℕ}
    (hc : ∀ x ∈ S, ∃ i ∈ U, x ∈ f i) (h : ∀ i ∈ U, a * (f i).ncard ≤ b) :
    a * S.ncard ≤ U.ncard * b := by
  let V := {p : κ × τ | p.1 ∈ U ∧ p.2 ∈ f p.1}
  have hh : S ⊆ Prod.snd '' V := by
    intro x hx
    obtain ⟨i,hi,hf⟩ := hc x hx
    exact ⟨(i,x),⟨hi,hf⟩,rfl⟩
  refine (Nat.mul_le_mul_left _ ((ncard_le_ncard hh).trans ncard_image_le)).trans ?_
  unfold V
  rw [count_pairs,Finset.mul_sum]
  have ht := Finset.sum_le_sum (s:=U.toFinset) fun i hi ↦ h i (mem_toFinset.mp hi)
  rwa [Finset.sum_const,smul_eq_mul,← ncard_eq_toFinset_card'] at ht

lemma count_fiber {S : Set τ} (U : Set κ) (f : τ → κ) {b : ℕ}
    (hf : ∀ x ∈ S, f x ∈ U) (h : ∀ i ∈ U, {x ∈ S | f x = i}.ncard ≤ b) :
    S.ncard ≤ U.ncard * b :=
  count_cover U (fun i ↦ {x ∈ S | f x = i}) (fun x hx ↦ ⟨f x,hf x hx,hx,rfl⟩) h

lemma projected {ι α : Type*} [Fintype ι] [Fintype α]
    {C : Set (ι → α)} (P : Set ι) (U : ι → Set α) {b : ℕ}
    (hu : ∀ i ∈ P, (U i).ncard ≤ b)
    (hv : ∀ f ∈ C, ∀ i ∈ P, f i ∈ U i)
    (hinj : ∀ f ∈ C, ∀ g ∈ C, (∀ i ∈ P, f i = g i) → f = g) :
    C.ncard ≤ b^P.ncard := by
  let T := (i : P) → ↥(U i)
  let toT (f : C) : T := fun i ↦ ⟨f.val i.val,hv f.val f.property i.val i.property⟩
  have hi : Injective toT := by
    intro f g h
    exact Subtype.ext (hinj _ f.property _ g.property fun i hi ↦
      congrArg Subtype.val (congrFun h ⟨i,hi⟩))
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  refine (Fintype.card_le_of_injective _ hi).trans ?_
  unfold T
  rw [Fintype.card_pi]
  have hc (i : P) : Fintype.card (U i) ≤ b := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact hu i.val i.property
  have hh := Finset.prod_le_prod' (s:=Finset.univ) fun i _ ↦ hc i
  rwa [Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at hh

end Rota.Delta.Pave
