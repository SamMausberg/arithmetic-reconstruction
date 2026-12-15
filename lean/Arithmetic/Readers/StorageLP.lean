import Arithmetic.Readers.StorageBlocks

/-!
The fixed-address linear program (2.7), in kernel notation.
Columns of identical type may be split. One kernel X(c) is assigned
to each column. A column used by reader A requires A ≤ X(c). Taking
the join of all its users' kernels is the least restrictive choice.
-/
noncomputable section
open scoped Classical
namespace ExactStorage

variable {K V C : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [Fintype C]

def lpNeed (U : C → Prop) (X : C → Submodule K V) (G : Submodule K V) (c : C) : Prop :=
  U c ∧ ¬ G ≤ X c

def lpWeight (w : C → ℝ) (U : C → Prop) :=
  ∑ c, if U c then w c else 0

def lpQuota (w : C → ℝ) (U : C → Prop) (X : C → Submodule K V)
    (A : Submodule K V) : Prop :=
  ∀ G : Submodule K V, rd G - rd A ≤ lpWeight w (lpNeed U X G)

def lpSublists (w : C → ℝ) (U : C → Prop) (X : C → Submodule K V) : Prop :=
  ∀ T : Finset C, (∀ c ∈ T, U c) →
    (∑ c ∈ T, w c) ≤ dimV K V - rd (⨅ c ∈ T, X c)

/-- One reader row of the fixed program. -/
structure LPRow (w : C → ℝ) (U : C → Prop) (X : C → Submodule K V)
    (A : Submodule K V) : Prop where
  included : ∀ c, U c → A ≤ X c
  demand : lpWeight w U = dimV K V - rd A
  quota : lpQuota w U X A

variable {w : C → ℝ} {U : C → Prop} {X Y : C → Submodule K V}
variable {A G : Submodule K V}

lemma lpWeight_filter (w : C → ℝ) (U : C → Prop) :
    lpWeight w U = ∑ c ∈ Finset.univ.filter U, w c := by
  rw [lpWeight,Finset.sum_filter]

lemma lpWeight_filter' (w : C → ℝ) (U : C → Prop) [d : DecidablePred U] :
    lpWeight w U = ∑ c ∈ Finset.univ.filter U, w c := by
  rw [lpWeight,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : U c <;> simp [h]

lemma lpWeight_mono (hw : ∀ c, 0 ≤ w c) {P Q : C → Prop}
    (h : ∀ c, P c → Q c) : lpWeight w P ≤ lpWeight w Q := by
  apply Finset.sum_le_sum
  intro c _
  by_cases hp : P c
  · simp [hp,h c hp]
  · simp only [if_neg hp]
    split
    · exact hw _
    · exact le_rfl

lemma lpWeight_split (w : C → ℝ) (U : C → Prop) (X : C → Submodule K V)
    (G : Submodule K V) :
    lpWeight w U = lpWeight w (lpNeed U X G) + lpWeight w (fun c => U c ∧ G ≤ X c) := by
  unfold lpWeight lpNeed
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : G ≤ X c <;> simp [h]

/-- The residual lower bounds are equivalent to all the sublist rank
inequalities once the total row weight is prescribed. -/
theorem lpQuota_iff [FiniteDimensional K V] (hw : ∀ c, 0 ≤ w c)
    (total : lpWeight w U = dimV K V - rd A) : lpQuota w U X A ↔ lpSublists w U X := by
  constructor
  · intro h T ht
    let G := ⨅ c ∈ T, X c
    have sub : T ⊆ Finset.univ.filter (fun c => U c ∧ G ≤ X c) := by
      intro c hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht c hc,
        iInf_le_of_le c (iInf_le_of_le hc le_rfl)⟩
    have p := Finset.sum_le_sum_of_subset_of_nonneg sub (f:=w) (fun c _ _ => hw c)
    rw [←lpWeight_filter' w (fun c => U c ∧ G ≤ X c)] at p
    change _ ≤ dimV K V - rd G
    linarith only [h G,total,p,lpWeight_split w U X G]
  · intro h G
    let T := Finset.univ.filter (fun c => U c ∧ G ≤ X c)
    have p := h T (fun c hc => (Finset.mem_filter.mp hc).2.1)
    have inc : G ≤ ⨅ c ∈ T, X c :=
      le_iInf (fun c => le_iInf (fun hc => (Finset.mem_filter.mp hc).2.2))
    have q := lpWeight_split w U X G
    rw [lpWeight_filter' w (fun c => U c ∧ G ≤ X c)] at q
    change lpWeight w U = lpWeight w (lpNeed U X G) + ∑ c ∈ T, w c at q
    linarith only [q,total,p,rd_mono inc]

lemma LPRow.refine (r : LPRow w U X A) (hw : ∀ c, 0 ≤ w c)
    (lo : ∀ c, U c → A ≤ Y c) (hi : ∀ c, Y c ≤ X c) : LPRow w U Y A := by
  refine ⟨lo,r.demand,fun G => (r.quota G).trans (lpWeight_mono hw ?_)⟩
  exact fun c hc => ⟨hc.1,fun e => hc.2 (e.trans (hi c))⟩

lemma LPRow.charge (r : LPRow w U X A) (hw : ∀ c, 0 ≤ w c) {P : C → Prop}
    (h : ∀ c, U c → (¬ G ≤ X c) → P c) : rd G - rd A ≤ lpWeight w P :=
  (r.quota G).trans (lpWeight_mono hw (fun c hc => h c hc.1 hc.2))

end ExactStorage
end
