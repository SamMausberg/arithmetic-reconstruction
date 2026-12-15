import Arithmetic.Bases.RepeatedPoints.RotaFullTemplates
import Arithmetic.Bases.RepeatedPoints.RotaFullOften

/-! Counts of marked, ultra and eligible points in a row. -/
noncomputable section
open scoped Classical
namespace Rota.Full
open Set Girth

variable {β ι : Type*} [Fintype β] [Fintype ι]
  {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}

lemma card_sum_prop {α : Type*} [Fintype α] (T : Set α) (P : α → Prop) [DecidablePred P] :
    {x ∈ T | P x}.ncard = ∑ i ∈ T.toFinset, if P i then 1 else 0 := by
  simp [Set.ncard_eq_toFinset_card']
  congr 1
  ext x
  simp

lemma card_sum_univ {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    {x | P x}.ncard = ∑ i, if P i then 1 else 0 := by
  simpa using card_sum_prop (α:=α) univ P

omit [Fintype β] [Fintype ι] in
lemma Params.ultra_heavy (P : Params n d L h k m) (B : ι → Set β) : ultra B n L ⊆ heavy B n k := by
  intro p hp
  have h : 8*L*n < 8*L*freq B p+n := hp
  have h1 : 1 ≤ L := P.Lpos
  have h2 := Nat.mul_le_mul_right n h1
  have hl : 8*L ≤ k^2 := by
    refine (show 8*L ≤ k from ?_).trans (Nat.le_self_pow (by decide) _)
    have := P.clo (q:=1) (by decide)
    rw [pow_one] at this
    omega
  change n ≤ k^2 * freq B p
  refine le_trans ?_ (Nat.mul_le_mul_right _ hl)
  nlinarith only [h,h2]

lemma Params.far_row (P : Params n d L h k m) (I : Inputs B n) (i : ι) : n ≤ 10^121 * (B i \ ultra B n L).ncard := by
  have he : loss B (B i) = ∑ p ∈ (B i).toFinset, (n - freq B p) := by
    have hp (p : β) : n - freq B p = ∑ j, if p ∉ B j then 1 else 0 := by
      rw [← card_sum_univ (fun j ↦ p ∉ B j)]
      have he := Set.ncard_add_ncard_compl {j | p ∈ B j}
      rw [Nat.card_eq_fintype_card,I.rows] at he
      change n - freq B p = {j | p ∈ B j}ᶜ.ncard
      unfold freq
      omega
    simp_rw [hp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← card_sum_prop (B i) (fun p ↦ p ∉ B j)]
    change (B j \ B i).ncard = (B i \ B j).ncard
    have h1 := Set.ncard_inter_add_ncard_diff_eq_ncard (B i) (B j)
    have h2 := Set.ncard_inter_add_ncard_diff_eq_ncard (B j) (B i)
    rw [inter_comm, I.sizes] at h1
    rw [I.sizes] at h2
    omega
  have hbound (p : β) : 10^121 * (n - freq B p) ≤
      n + 10^121 * n * (if p ∉ ultra B n L then 1 else 0) := by
    split
    · omega
    rename_i h
    have hp := not_not.mp h
    have h' : 8*L*n < 8*L*freq B p+n := hp
    have hl : 10^121 ≤ 8*L := by have := P.lo; omega
    refine (Nat.mul_le_mul_right _ hl).trans ?_
    rw [Nat.mul_sub]
    omega
  have hu := Finset.sum_le_sum (s:=(B i).toFinset) (fun p _ ↦ hbound p)
  rw [← Finset.mul_sum, ← he, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    ← Set.ncard_eq_toFinset_card', I.sizes, ← Finset.mul_sum, ← card_sum_prop (B i) (fun p ↦ p ∉ ultra B n L)] at hu
  have hfar := I.far (B i) (I.sizes i).le
  apply le_of_mul_le_mul_left (a:=n) _ P.npos
  change n * n ≤ n * (10^121 * {p ∈ B i | p ∉ ultra B n L}.ncard)
  nlinarith only [hu,hfar, Nat.zero_le (n*n)]

namespace Config
variable (X : Config M B n d L h k m)

include X in
lemma freq_le (p : β) : freq B p ≤ n := by
  refine (Set.ncard_le_ncard (subset_univ _)).trans ?_
  simp [Nat.card_eq_fintype_card,X.input.rows]

include X in
lemma ultra_heavy : ultra B n L ⊆ heavy B n k := X.par.ultra_heavy B

include X in
lemma far_row (i : ι) : n ≤ 10^121 * (B i \ ultra B n L).ncard :=
  X.par.far_row X.input i

lemma fixed_small (i : ι) : k^20 * (X.fixed i).ncard ≤ 2*n := by
  have h := (Set.ncard_union_le (X.D i) (B i ∩ X.W)).trans <|
    Nat.add_le_add (X.flats.tiny i) (Set.ncard_le_ncard inter_subset_right)
  have hd : k^20*d ≤ n :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right X.par.kpos (by decide))).trans X.par.large
  refine (Nat.mul_le_mul_left _ h).trans ?_
  rw [Nat.mul_add]
  have := X.flats.small
  omega

lemma ordinary_many (i : ι) :
    n ≤ 10^122 * {p ∈ X.base i | X.smallPoint p}.ncard := by
  have hsub : B i \ ultra B n L ⊆ {p ∈ X.base i | X.smallPoint p} ∪ X.fixed i := by
    rintro p ⟨hp,hu⟩
    by_cases hv : p ∈ X.fixed i
    · exact .inr hv
    have hb : p ∈ X.base i := ⟨hp,hv⟩
    exact .inl ⟨hb,hu,X.unmarked hb⟩
  have h := (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
  have hfar := (X.far_row i).trans (Nat.mul_le_mul_left _ h)
  have hl : 10^130 ≤ k^20 :=
    X.par.Lbig.trans (X.par.Lk.trans (Nat.le_self_pow (by decide) _))
  have hfixed := (Nat.mul_le_mul_right (X.fixed i).ncard hl).trans (X.fixed_small i)
  rw [Nat.mul_add] at hfar
  omega

lemma base_le (i : ι) : (X.base i).ncard ≤ n :=
  (Set.ncard_le_ncard (X.base_sub i)).trans_eq (X.input.sizes i)

lemma elig_le (i : ι) : (X.eligible i).ncard ≤ n :=
  (Set.ncard_le_ncard (X.eligible_sub i)).trans (X.base_le i)

lemma passive_positive (i : ι) : 0 < (X.passive i).ncard := by
  have := X.many_passive i
  have := X.par.kpos
  omega

end Config

end Rota.Full
