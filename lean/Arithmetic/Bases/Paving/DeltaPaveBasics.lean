import Mathlib.Algebra.BigOperators.Ring.Finset
import Arithmetic.Bases.Prefix.DeltaRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Proper placements in a paving matroid. All counts refer to the known rows. -/
noncomputable section
open scoped Classical
open Set Function
namespace Rota.Delta.Pave

lemma count {τ : Type*} [Fintype τ] (s : Set τ) :
    s.ncard = ∑ i, if i ∈ s then 1 else 0 := by
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]

lemma count_prod {τ υ : Type*} [Fintype τ] [Fintype υ] (s : Set (τ × υ)) :
    s.ncard = ∑ x, {y | (x,y) ∈ s}.ncard := by
  rw [count,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ ↦ (count _).symm

lemma count_prod' {τ υ : Type*} [Fintype τ] [Fintype υ] (s : Set (τ × υ)) :
    s.ncard = ∑ y, {x | (x,y) ∈ s}.ncard := by
  rw [count,Fintype.sum_prod_type,Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ (count _).symm

lemma count_ite {τ : Type*} [Fintype τ] (s : Set τ) (t : ℕ) :
    ∑ i, (if i ∈ s then t else 0) = s.ncard * t := by
  rw [count,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by split <;> simp

lemma sum_on {τ : Type*} [Fintype τ] (s : Set τ) (f : τ → ℕ) :
    ∑ i ∈ s.toFinset, f i ≤ ∑ i, f i :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _

lemma count_pairs {τ υ : Type*} [Fintype τ] [Fintype υ] (s : Set τ) (f : τ → Set υ) :
    {p : τ × υ | p.1 ∈ s ∧ p.2 ∈ f p.1}.ncard = ∑ x ∈ s.toFinset, (f x).ncard := by
  rw [count_prod]
  have h : s.toFinset = Finset.univ.filter (· ∈ s) := by ext; simp
  rw [h,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [hi]

lemma many {τ : Type*} [Fintype τ] {f : τ → ℕ} {s : Set τ} {b : ℕ}
    (h : ∀ i ∈ s, b ≤ f i) : s.ncard * b ≤ ∑ i, f i := by
  rw [← count_ite]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split
  · exact h _ ‹_›
  exact Nat.zero_le _

lemma few {τ : Type*} [Fintype τ] {f : τ → ℕ} {b : ℕ}
    (h : ∀ i, f i ≤ b) : ∑ i, f i ≤ Fintype.card τ * b := by
  simpa only [Finset.sum_const,smul_eq_mul,Finset.card_univ] using
    Finset.sum_le_sum (s:=Finset.univ) fun i _ ↦ h i

structure Input {α ι : Type*} [Fintype ι]
    (R : Rank α) (B : ι → Set α) (n : ℕ) : Prop where
  rank : R univ = n
  rows : Fintype.card ι + 1 = n
  paving : ∀ S, S.ncard < n → R S = S.ncard
  base : ∀ i, R.Base (B i)

def Wall {α : Type*} (R : Rank α) (n : ℕ) (F : Set α) : Prop :=
  R.cl F = F ∧ R F + 1 = n

structure Proper {α ι : Type*} {n : ℕ} (B : ι → Set α) (A : ι → Fin n → α) : Prop where
  row : ∀ i, BijOn (A i) univ (B i)
  col : ∀ j, Injective (fun i ↦ A i j)

def column {α ι : Type*} {n : ℕ} (A : ι → Fin n → α) (j : Fin n) : Set α :=
  range fun i ↦ A i j

def hyper {α ι : Type*} {n : ℕ} (R : Rank α) (A : ι → Fin n → α) (j : Fin n) :=
  R.cl (column A j)

def Ready {α ι : Type*} {n : ℕ} (R : Rank α) (A : ι → Fin n → α) : Prop :=
  ∀ (J : Set (Fin n)) (S : Set α), (∀ j ∈ J, S ⊆ hyper R A j) → R S + J.ncard ≤ n

def weight {α ι : Type*} [Fintype ι] (B : ι → Set α) (F : Set α) : ℕ :=
  ∑ i, (B i ∩ F).ncard

def cells {α ι : Type*} {n : ℕ} (A : ι → Fin n → α) (F : Set α) : Set (ι × Fin n) :=
  {v | A v.1 v.2 ∈ F}

def Small {α ι : Type*} [Fintype ι] (B : ι → Set α) (n : ℕ) (F : Set α) : Prop :=
  10^12 * weight B F ≤ n^2

structure Light {α ι : Type*} (B : ι → Set α) (n : ℕ) : Prop where
  big : 10^26 ≤ n
  rare : ∀ x, {i | x ∈ B i}.ncard ≤ n/10^26

variable {α ι : Type*} {n : ℕ}
    {R : Rank α} {B : ι → Set α} {A : ι → Fin n → α}
    {F G S : Set α} {i : ι} {j l : Fin n}

lemma Proper.mem (P : Proper B A) (i : ι) (j : Fin n) : A i j ∈ B i :=
  (P.row i).mapsTo (mem_univ _)

lemma Proper.inj (P : Proper B A) (i : ι) : Injective (A i) :=
  fun _ _ h ↦ (P.row i).injOn (mem_univ _) (mem_univ _) h

lemma column_mem (A : ι → Fin n → α) (i : ι) (j : Fin n) : A i j ∈ column A j :=
  ⟨i,rfl⟩

lemma col_sub (R : Rank α) (A : ι → Fin n → α) (j : Fin n) :
    column A j ⊆ hyper R A j := R.subset_cl _

lemma Proper.row_card (P : Proper B A) (i : ι) (F : Set α) :
    {j | A i j ∈ F}.ncard = (B i ∩ F).ncard := by
  refine ncard_congr (fun j _ ↦ A i j) (fun j h ↦ ⟨P.mem i j,h⟩)
    (fun _ _ _ _ hh ↦ P.inj i hh) ?_
  rintro x ⟨hx,hf⟩
  obtain ⟨j,_,rfl⟩ := (P.row i).surjOn hx
  exact ⟨j,hf,rfl⟩

variable [Fintype ι]

lemma Proper.cells (P : Proper B A) (F : Set α) : (cells A F).ncard = weight B F := by
  rw [count_prod]
  exact Finset.sum_congr rfl fun i _ ↦ P.row_card i F

namespace Input
variable (X : Input R B n)
include X

lemma size (i : ι) : (B i).ncard = n := (R.base_ncard (X.base i)).trans X.rank

lemma pos : 0 < n := by have := X.rows; omega

lemma card_col (P : Proper B A) (j : Fin n) : (column A j).ncard + 1 = n := by
  rw [column,ncard_range_of_injective (P.col j),Nat.card_eq_fintype_card]
  exact X.rows

lemma rank_col (P : Proper B A) (j : Fin n) : R (column A j) + 1 = n := by
  have h := X.card_col P j
  rwa [X.paving _ (by omega : (column A j).ncard < n)]

variable [Fintype α]

lemma wall (P : Proper B A) (j : Fin n) : Wall R n (hyper R A j) :=
  ⟨R.cl_closed _, by rw [hyper,R.cl_rank]; exact X.rank_col P j⟩

omit [Fintype α] in
lemma not_sub (h : Wall R n F) (i : ι) : ¬ B i ⊆ F := by
  intro hs
  have hr := (X.base i).1.trans X.rank
  have := h.2
  have := R.mono hs
  omega

lemma unique (hF : Wall R n F) (hG : Wall R n G) (h : n ≤ (F ∩ G).ncard + 1) :
    F = G := by
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (show n-1 ≤ (F ∩ G).ncard by omega)
  have hp : R T = n-1 := (X.paving T (by have := X.pos; omega)).trans ht
  have hf : R.cl T = F :=
    (R.cl_eq (hT.trans inter_subset_left) (by have := hF.2; omega)).trans hF.1
  have hg : R.cl T = G :=
    (R.cl_eq (hT.trans inter_subset_right) (by have := hG.2; omega)).trans hG.1
  exact hf.symm.trans hg

lemma inter (hF : Wall R n F) (hG : Wall R n G) (hne : F ≠ G) :
    (F ∩ G).ncard + 2 ≤ n := by
  have h : ¬ n ≤ (F ∩ G).ncard + 1 := fun hh ↦ hne (X.unique hF hG hh)
  omega

lemma budget (S : Set α) : weight B S ≤ n^2 := by
  have h := few (f:=fun i ↦ (B i ∩ S).ncard)
    (fun i ↦ (ncard_le_ncard inter_subset_left).trans_eq (X.size i))
  exact h.trans ((Nat.mul_le_mul_right n (by have := X.rows; omega : Fintype.card ι ≤ n)).trans_eq
    (pow_two n).symm)

end Input
end Rota.Delta.Pave
