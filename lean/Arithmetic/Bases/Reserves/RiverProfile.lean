import Arithmetic.Bases.Reserves.RiverCharges

/-!
# Counting how many tests a pair of rows survives

A row pays one unit when it is exceptional for a new test. The rank of
two rows modulo the current kernel, after removing all charged labels,
is at most their combined payments. This keeps the argument independent
of any choice of representatives for the linear forms.
-/
noncomputable section
namespace Rota.Girth.River
open Set Matroid Module Submodule Pivot
open scoped Classical

variable {α ι V K : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype α] [Fintype ι]
    {v : α → V} {c : α → ι} {D : ι → Set α} {T W L : Submodule K V}
    {A X Y : ι → ι → α} {P : ι → ι → Prop} {n d k t : ℕ}
    {i j l : ι} {U U' : Set ι} {Q Q' : Set α} {e : ι → ℕ}

def pair (c : α → ι) (Q : Set α) (i j : ι) : Set α :=
  {x | (c x = i ∨ c x = j) ∧ x ∉ Q}

def Profile (v : α → V) (c : α → ι) (Q : Set α) (T : Submodule K V) (e : ι → ℕ) : Prop :=
  ∀ i j, dimAt v T (pair c Q i j) ≤ finrank K T + e i + e j

def Budget (d t : ℕ) (e : ι → ℕ) : Prop :=
  2*(∑ i, e i) + 3*t ≤ 2*t*d + t*t

def bump (e : ι → ℕ) (F : Set ι) (i : ι) := e i + if i ∈ F then 1 else 0

lemma Budget.bump_one (h : Budget d t e) {F : Set ι} (hf : F.ncard+1 ≤ d+t) :
    Budget d (t+1) (bump e F) := by
  unfold Budget at *
  unfold bump
  rw [Finset.sum_add_distrib,← Pivot.count_sum F]
  nlinarith only [h,hf]

omit [Fintype α] [Fintype ι] in
lemma Profile.mono (h : Profile v c Q T e) (hq : Q ⊆ Q') :
    Profile v c Q' T e := by
  intro i j
  exact le_trans (dimAt_mono (show pair c Q' i j ⊆ pair c Q i j from
    fun _ hx ↦ ⟨hx.1,mt (@hq _) hx.2⟩)) (h i j)

omit [Fintype α] [Fintype ι] in
lemma Profile.advance (h : Profile v c Q T e) {F : Set ι}
    (hw : W ≤ T) (hl : T ⊓ L ≤ W) (he : finrank K W + 1 = finrank K T)
    (hv : ∀ x, c x ∉ F → x ∉ Q → v x ∈ L) :
    Profile v c Q W (bump e F) := by
  intro i j
  have h₀ := h i j
  let R := hull K v (pair c Q i j)
  have hle : W ⊔ R ≤ T ⊔ R := sup_le_sup hw le_rfl
  have hm := Submodule.finrank_mono hle
  unfold bump dimAt at *
  by_cases hi : i ∈ F
  · rw [if_pos hi]
    unfold R at hm
    omega
  by_cases hj : j ∈ F
  · rw [if_pos hj]
    unfold R at hm
    omega
  have hr : R ≤ L := by
    apply hull_le
    rintro x ⟨hx,hq⟩
    refine hv x ?_ hq
    rcases hx with hxi|hxj
    · rwa [hxi]
    rwa [hxj]
  have hi' : W ⊓ R = T ⊓ R := by
    exact le_antisymm (inf_le_inf hw le_rfl)
      (le_inf ((inf_le_inf le_rfl hr).trans hl) inf_le_right)
  have hf := W.finrank_sup_add_finrank_inf_eq R
  have ht := T.finrank_sup_add_finrank_inf_eq R
  rw [hi'] at hf
  unfold R at hf ht
  omega

/-- All earlier charges, the current row seeds, and all reference labels
which may be tested in a given collection of marked columns. -/
def guard (M : Matroid α) (c : α → ι) (Q : Set α) (D : ι → Set α)
    (A : ι → ι → α) (P : ι → ι → Prop) (X : ι → ι → α) (U : Set ι) : Set α :=
  Q ∪ charge M c A P X U ∪ paid D

omit [Fintype α] in
lemma guard_mono {M : Matroid α} (h : U ⊆ U') :
    guard M c Q D A P X U ⊆ guard M c Q D A P X U' :=
  union_subset_union (union_subset_union (Subset.rfl) (charge_mono h)) Subset.rfl

lemma Witness.profile (h : Witness (original K v) c A P X U Y j)
    (a : Placed v c T D A P k) (hx : Best (original K v) c A P X)
    (s : Space (original K v) P n d k) (ht : k ≤ t)
    (hp : Profile v c (guard (original K v) c Q D A P X U) W e)
    (hb : Budget d t e) (hnew : ¬ W ≤ hull K v (col Y j)) :
    ∃ W' : Submodule K V, ∃ e' : ι → ℕ, W' ≤ W ∧ finrank K W' + 1 = finrank K W ∧
      Profile v c (guard (original K v) c Q D A P X U) W' e' ∧ Budget d (t+1) e' := by
  obtain ⟨W',hw,hl,he⟩ := cut hnew
  refine ⟨W',bump e (exceptRows (original K v) P Y j),hw,he,
    hp.advance hw hl he ?_,hb.bump_one ((h.exceptions s).trans (Nat.add_le_add_left ht _))⟩
  intro x hi hq
  exact h.covers a hx hi (fun hd ↦ hq (Or.inr hd)) (fun hh ↦ hq (Or.inl (Or.inr hh)))

end Rota.Girth.River
