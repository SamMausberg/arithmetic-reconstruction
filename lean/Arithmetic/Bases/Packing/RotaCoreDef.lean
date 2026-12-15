import Arithmetic.Bases.LabelledGirth.RotaGirthRank
import Arithmetic.Bases.Arrays.RotaRegularMatch
import Arithmetic.Bases.Arrays.RotaExchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A frozen prefix for the ordinary-row packing problem

All ranks here are on labelled occurrences. The lower bound in `Capacity`
counts the labels of the distinguished ordinary rows separately.
-/
noncomputable section
open scoped Classical
namespace Rota.Concentrated
open Matroid Girth Set Regular

variable {α ι : Type*} [Fintype α] [Fintype ι]
    {M : Matroid α} {c b : α → ι} {n : ℕ} {X Y : Set α} {E I : Set ι}

structure Input (M : Matroid α) (c : α → ι) (n : ℕ) : Prop where
  ground : M.E = Set.univ
  rank : M.eRank = n
  card : Fintype.card ι = n
  base : ∀ i, M.IsBase (fiber c i)

def cohort (c : α → ι) (E : Set ι) := c ⁻¹' E

def Sorted (T : Set α) (c b : α → ι) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, b x = b y → c x = c y → x = y

def Capacity (M : Matroid α) (c b : α → ι) (E I : Set ι) (n : ℕ) : Prop :=
  ∀ X : Set α, n * E.ncard + (E ∪ I)ᶜ.ncard * rk M X + (X ∩ cohort c I).ncard ≤
    ∑ j, rk M (part (cohort c E) b j ∪ X)

structure Prefix (M : Matroid α) (c b : α → ι) (E I : Set ι) (n : ℕ) : Prop where
  sorted : Sorted (cohort c E) c b
  size : ∀ j, (part (cohort c E) b j).ncard = E.ncard
  indep : ∀ j, M.Indep (part (cohort c E) b j)
  capacity : Capacity M c b E I n

lemma rk_coe (M : Matroid α) (X : Set α) : (rk M X : ℕ∞) = M.eRk X :=
  ENat.coe_toNat (rk_finite M X)

lemma rk_sub (M : Matroid α) (X Y : Set α) :
    rk M (X ∩ Y) + rk M (X ∪ Y) ≤ rk M X + rk M Y := by
  have h := M.eRk_inter_add_eRk_union_le X Y
  rw [← rk_coe,← rk_coe,← rk_coe,← rk_coe] at h
  exact_mod_cast h

lemma rk_cap (M : Matroid α) (X : Set α) : rk M X ≤ X.ncard := by
  have h := M.eRk_le_encard X
  rw [← rk_coe,← (toFinite X).cast_ncard_eq] at h
  exact_mod_cast h

lemma rk_union_cap (M : Matroid α) (X Y : Set α) :
    rk M (X ∪ Y) ≤ rk M X + Y.ncard := by
  have := rk_sub M X Y
  have := rk_cap M Y
  omega

lemma indep_rk (h : X.ncard ≤ rk M X) : M.Indep X := by
  rw [Matroid.indep_iff_eRk_eq_encard_of_finite (toFinite X),← rk_coe,
    ← (toFinite X).cast_ncard_eq]
  exact_mod_cast le_antisymm (rk_cap M X) h

omit [Fintype α] [Fintype ι] in
lemma base_size (hr : M.eRank = n) (h : M.IsBase X) : X.ncard = n := by
  rw [Set.ncard,h.encard_eq_eRank,hr,ENat.toNat_coe]

omit [Fintype α] in
lemma Input.rows (h : Input M c n) (i : ι) : (fiber c i).ncard = n :=
  base_size h.rank (h.base i)

lemma Input.bound (h : Input M c n) (X : Set α) : rk M X ≤ n := by
  have hu := M.eRk_le_eRank X
  rw [← rk_coe,h.rank] at hu
  exact_mod_cast hu

lemma Input.onRows (h : Input M c n) (X : Set α) (i : ι) :
    (part X c i).ncard ≤ rk M X := by
  have hi : M.Indep (part X c i) := (h.base i).indep.subset (fun _ hx ↦ hx.2)
  rw [← rk_of_indep hi]
  exact rk_mono M (fun _ hx ↦ hx.1)

lemma count_rows (X : Set α) (c : α → ι) (I : Set ι) :
    (X ∩ cohort c I).ncard = ∑ i ∈ I.toFinset, (part X c i).ncard := by
  rw [← count_on]
  congr 1
  ext
  simp [cohort]

lemma Input.count (h : Input M c n) (I : Set ι) :
    (cohort c I).ncard = I.ncard*n := by
  have he := count_rows Set.univ c I
  rw [univ_inter] at he
  have hp (i : ι) : part Set.univ c i = fiber c i := by ext; simp [part,fiber]
  simpa [hp,h.rows,Set.ncard_eq_toFinset_card'] using he

lemma Input.mass (h : Input M c n) (X : Set α) (I : Set ι) :
    (X ∩ cohort c I).ncard ≤ I.ncard * rk M X := by
  rw [count_rows]
  exact (Finset.sum_le_sum fun i _ ↦ h.onRows X i).trans_eq
    (by simp [Set.ncard_eq_toFinset_card'])

lemma Input.total (h : Input M c n) : (Set.univ : Set α).ncard = n*n := by
  simpa [cohort,Set.ncard_univ,Nat.card_eq_fintype_card,h.card] using h.count Set.univ

omit [Fintype α] in
lemma Input.countGroups (h : Input M c n) (hd : Disjoint E I) :
    (E ∪ I)ᶜ.ncard + E.ncard + I.ncard = n := by
  have hu := Set.ncard_add_ncard_compl (E ∪ I)
  rw [Set.ncard_union_eq hd,Nat.card_eq_fintype_card,h.card] at hu
  omega

lemma Input.outside (h : Input M c n) (X : Set α) (I : Set ι) :
    I.ncard * (n - rk M X) ≤ (cohort c I \ X).ncard := by
  have hv := Set.ncard_diff_add_ncard_of_subset
    (show X ∩ cohort c I ⊆ cohort c I from inter_subset_right)
  rw [inter_comm,diff_self_inter,h.count] at hv
  rw [Nat.mul_sub]
  have := h.mass X I
  rw [inter_comm] at this
  omega

end Rota.Concentrated
