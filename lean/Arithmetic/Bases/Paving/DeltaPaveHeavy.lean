import Arithmetic.Bases.Paving.DeltaPaveBasics

/-! There are few hyperplanes of large weight. -/
noncomputable section
open scoped Classical
open Set Function
namespace Rota.Delta.Pave
variable {α ι : Type*} [Fintype α] [Fintype ι] {n : ℕ}
    {R : Rank α} {B : ι → Set α} {A : ι → Fin n → α}
    {F G S : Set α} {i : ι} {j l : Fin n}

lemma weight_add (B : ι → Set α) (F G : Set α) :
    weight B (F ∪ G) + weight B (F ∩ G) = weight B F + weight B G := by
  unfold weight
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inter_union_distrib_left,inter_inter_distrib_left,ncard_union_add_ncard_inter]

lemma weight_support (B : ι → Set α) (F : Set α) :
    weight B F = ∑ x ∈ F.toFinset, {i | x ∈ B i}.ncard := by
  rw [← count_pairs F (fun x ↦ {i | x ∈ B i}),count_prod']
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ext x
  simp [and_comm]

lemma Light.weight_le (L : Light B n) {F : Set α} (h : F.ncard ≤ n) :
    weight B F ≤ n * (n/10^26) := by
  rw [weight_support]
  have hv := Finset.sum_le_sum (s:=F.toFinset) fun x _ ↦ L.rare x
  rw [Finset.sum_const,smul_eq_mul,← ncard_eq_toFinset_card'] at hv
  exact hv.trans (Nat.mul_le_mul_right _ h)

lemma Light.small (L : Light B n) {F : Set α} (h : F.ncard ≤ n) : Small B n F := by
  unfold Small
  refine (Nat.mul_le_mul_left _ (L.weight_le h)).trans ?_
  rw [pow_two,mul_left_comm]
  exact Nat.mul_le_mul_left _ (by omega)

lemma Light.col_bound (X : Input R B n) (L : Light B n) (P : Proper B A) (j : Fin n) :
    weight B (column A j) ≤ n * (n/10^26) :=
  L.weight_le (by have := X.card_col P j; omega)

lemma weight_inter_union (B : ι → Set α) (F : Set α)
    (U : Set (Set α)) (b : ℕ) (h : ∀ G ∈ U, weight B (F ∩ G) ≤ b) :
    weight B (F ∩ ⋃₀ U) ≤ U.ncard * b := by
  induction U, Set.toFinite U using Set.Finite.induction_on with
  | empty => simp [weight]
  | @insert G U hg _ ih =>
    have h₁ := h G (mem_insert _ _)
    have h₂ := ih (fun _ hu ↦ h _ (mem_insert_of_mem _ hu))
    rw [sUnion_insert,inter_union_distrib_left,ncard_insert_of_notMem hg,Nat.add_mul,one_mul]
    have hh := weight_add B (F ∩ G) (F ∩ ⋃₀ U)
    omega

namespace Input
variable (X : Input R B n) (L : Light B n)
include X L

lemma overlap (hF : Wall R n F) (hG : Wall R n G) (hn : F ≠ G) :
    weight B (F ∩ G) ≤ n * (n/10^26) :=
  L.weight_le (by have := X.inter hF hG hn; omega)

lemma second (hF : Wall R n F) (hG : Wall R n G) (hn : F ≠ G)
    (hm : weight B F ≤ weight B G) :
    2 * weight B F ≤ n^2 + n * (n/10^26) := by
  have := X.overlap L hF hG hn
  have := X.budget (F ∪ G)
  have := weight_add B F G
  omega

lemma pack (U : Set (Set α)) (h : ∀ G ∈ U, Wall R n G) :
    ∑ F ∈ U.toFinset, weight B F ≤ weight B (⋃₀ U) + U.ncard^2 * (n * (n/10^26)) := by
  induction U, Set.toFinite U using Set.Finite.induction_on with
  | empty => simp
  | @insert G U hg _ ih =>
    have hG := h G (mem_insert _ _)
    have hU : ∀ F ∈ U, Wall R n F := fun F hf ↦ h F (mem_insert_of_mem _ hf)
    have h₁ := weight_inter_union B G U (n*(n/10^26))
      (fun F hf ↦ X.overlap L hG (hU F hf) (fun e ↦ hg (e.symm ▸ hf)))
    have h₂ := ih hU
    have h₃ := weight_add B G (⋃₀ U)
    have h₄ : U.ncard^2 + U.ncard ≤ (U.ncard+1)^2 := by nlinarith
    have hh := Nat.mul_le_mul_right (n*(n/10^26)) h₄
    rw [Nat.add_mul] at hh
    have hfin (K : Set (Set α)) (hk : K = insert G U) :
        K.toFinset = insert G U.toFinset := by
      ext; simp [hk]
    rw [hfin _ rfl,Finset.sum_insert (by simpa using hg),sUnion_insert,
      ncard_insert_of_notMem hg]
    omega

lemma heavy_card :
    {F | Wall R n F ∧ ¬ Small B n F}.ncard < 2*10^12 := by
  by_contra! hb
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq hb
  have hw : ∀ F ∈ U, Wall R n F := fun _ hf ↦ (hu hf).1
  have he : U.ncard * n^2 ≤ 10^12 * ∑ F ∈ U.toFinset, weight B F := by
    rw [Finset.mul_sum,show U.ncard * n^2 = ∑ _ ∈ U.toFinset, n^2 by
      rw [Finset.sum_const,smul_eq_mul,← ncard_eq_toFinset_card']]
    exact Finset.sum_le_sum fun F hf ↦ (lt_of_not_ge (hu (mem_toFinset.mp hf)).2).le
  have hf := X.pack L U hw
  rw [hc] at he hf
  have hh := Nat.mul_le_mul_left n (Nat.div_mul_le_self n (10^26))
  have hn : 0 < n^2 := by have := X.pos; positivity
  rw [← Nat.mul_assoc] at hh
  have hd := X.budget (⋃₀ U)
  rw [← pow_two] at hh
  omega

end Input
end Rota.Delta.Pave
