import Arithmetic.Bases.Packing.RotaCoreDense

/-! Measuring concentration by omissions from a common support. -/
noncomputable section
open scoped Classical
namespace Rota.Concentrated
open Set Matroid Girth Regular
variable {α β ι : Type*} [Fintype α] [Fintype ι] [Fintype β]
    {M : Matroid α} {p : α → β} {c : α → ι} {U S : Set β}
    {n d t : ℕ}

def omissions (p : α → β) (S : Set β) (n : ℕ) :=
  ∑ z ∈ S.toFinset, (n - (fiber p z).ncard)

omit [Fintype α] [Fintype ι] in
lemma omissions_mono (p : α → β) (n : ℕ) (hu : U ⊆ S) :
    omissions p U n ≤ omissions p S n :=
  Finset.sum_le_sum_of_subset (fun _ hz ↦ Set.mem_toFinset.mpr (hu (Set.mem_toFinset.mp hz)))

omit [Fintype α] [Fintype ι] in
lemma omissions_small (p : α → β) (n : ℕ) (U : Set β)
    (hu : ∀ z ∈ U, 10^50*(n - (fiber p z).ncard) ≤ n) :
    10^50*omissions p U n ≤ U.ncard*n := by
  unfold omissions
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun z hz ↦ hu z (Set.mem_toFinset.mp hz)).trans_eq
    (by rw [Finset.sum_const,smul_eq_mul,Set.ncard_eq_toFinset_card' U])

omit [Fintype α] [Fintype ι] in
lemma omissions_large (p : α → β) (n : ℕ) (U : Set β)
    (hu : ∀ z ∈ U, n ≤ 10^50*(n - (fiber p z).ncard)) :
    U.ncard*n ≤ 10^50*omissions p U n := by
  unfold omissions
  rw [Finset.mul_sum]
  have he : U.ncard*n = ∑ _z ∈ U.toFinset, n := by
    rw [Finset.sum_const,smul_eq_mul,Set.ncard_eq_toFinset_card' U]
  rw [he]
  exact Finset.sum_le_sum fun z hz ↦ hu z (Set.mem_toFinset.mp hz)

lemma mass_identity (h : Input M c n) (g : Geometry M p n d) (hs : S.ncard ≤ n) :
    (cohort p Sᶜ).ncard = (n-S.ncard)*n + omissions p S n := by
  have hm (z : β) : (fiber p z).ncard ≤ n := by
    have hi : InjOn c (fiber p z) := fun x hx y hy he ↦ h.clean g (c y) he rfl
      ((show p x = z from hx).trans (show p y = z from hy).symm)
    rw [← ncard_image_of_injOn hi,← h.card,← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _
  have hu : (cohort p S).ncard = ∑ z ∈ S.toFinset, (fiber p z).ncard := by
    have he := count_rows Set.univ p S
    have hp (z : β) : part Set.univ p z = fiber p z := by ext; simp [part,fiber]
    simpa only [univ_inter,hp] using he
  have he : omissions p S n + (cohort p S).ncard = S.ncard*n := by
    rw [omissions,hu,← Finset.sum_add_distrib]
    have ht (z : β) := Nat.sub_add_cancel (hm z)
    simp_rw [ht]
    rw [Finset.sum_const,smul_eq_mul,Set.ncard_eq_toFinset_card' S]
  have ht := Set.ncard_add_ncard_compl (cohort p S)
  rw [← Set.ncard_univ,h.total] at ht
  change (cohort p S)ᶜ.ncard = _
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right n hs
  omega

lemma many_frequent (h : Input M c n) (g : Geometry M p n d) (hn : 0 < n)
    (hs : S.ncard ≤ n) (hm : 10^120*(cohort p Sᶜ).ncard ≤ n^2) :
    ∃ U ⊆ S, 10^70*(n-U.ncard) ≤ n ∧
      (∀ z ∈ U, 10^50*(n - (fiber p z).ncard) ≤ n) ∧ 10^50*(cohort p Uᶜ).ncard ≤ 2*n^2 := by
  let U := {z ∈ S | 10^50*(n - (fiber p z).ncard) ≤ n}
  have hu : U ⊆ S := fun _ hz ↦ hz.1
  have hf : ∀ z ∈ U, 10^50*(n - (fiber p z).ncard) ≤ n := fun _ hz ↦ hz.2
  have hv := omissions_large p n (S \ U) (by
    intro z hz
    exact le_of_not_ge (fun hh ↦ hz.2 ⟨hz.1,hh⟩))
  have hw := (omissions_mono p n (show S \ U ⊆ S from diff_subset))
  have hu' := (ncard_le_ncard hu).trans hs
  have hmass : (n-U.ncard)*n ≤ 10^50*(cohort p Sᶜ).ncard := by
    rw [mass_identity h g hs]
    have he := ncard_diff_add_ncard_of_subset hu
    have he' : n-U.ncard = (n-S.ncard) + (S \ U).ncard := by omega
    rw [he',Nat.add_mul,Nat.mul_add]
    omega
  have hlo : 10^70*(n-U.ncard) ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ hn
    rw [Nat.mul_assoc]
    rw [sq] at hm
    omega
  refine ⟨U,hu,hlo,hf,?_⟩
  rw [mass_identity h g hu',Nat.mul_add,← Nat.mul_assoc,sq]
  have h₁ : 10^50*(n-U.ncard) ≤ n := by omega
  have h₂ := Nat.mul_le_mul_right n h₁
  have h₃ := (omissions_small p n U hf).trans (Nat.mul_le_mul_right n hu')
  omega

end Rota.Concentrated
