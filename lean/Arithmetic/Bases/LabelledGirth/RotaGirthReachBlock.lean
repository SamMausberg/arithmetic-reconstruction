import Arithmetic.Bases.LabelledGirth.RotaGirthPowerRepair
import Arithmetic.Bases.LabelledGirth.RotaGirthPowerFlexCount
import Arithmetic.Bases.LabelledGirth.RotaGirthReachDef

/-!
# A local optimum with some columns excluded

A move may change an arbitrary layout on a bounded set of columns while
keeping the marked cells and the excluded columns fixed. The four-column
version of the triangle argument gives a large span for any deficient
column at a local optimum.
-/

noncomputable section
namespace Rota.Girth.Pivot

open Set Matroid
open scoped Classical

variable {α ι : Type*} {M : Matroid α} {c : α → ι}
  {X Y Z : ι → ι → α} {P : ι → ι → Prop} {E U V : Set ι}
  {n d T t r : ℕ} {i j k l m : ι}

structure Move (c : α → ι) (P : ι → ι → Prop)
    (X : ι → ι → α) (E : Set ι) (Y : ι → ι → α) (U : Set ι) : Prop where
  layout : Layout c Y
  fixed : fixes X P Y
  banned : ∀ k ∈ E, ∀ i, Y i k = X i k
  stay : agreeOff X Y U

lemma Move.id (hX : Layout c X) (P : ι → ι → Prop) (E : Set ι) :
    Move c P X E X ∅ :=
  ⟨hX, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

lemma Move.chain (h : Move c P X E Y U) (h' : Move c P Y E Z V) :
    Move c P X E Z (U ∪ V) := by
  refine ⟨h'.layout, fixes_chain h.fixed h'.fixed,
    fun k hk i ↦ (h'.banned k hk i).trans (h.banned k hk i), ?_⟩
  intro k hk i
  exact (h'.stay k (fun hv ↦ hk (Or.inr hv)) i).trans (h.stay k (fun hu ↦ hk (Or.inl hu)) i)

lemma Move.shrink {E' : Set ι} (h : Move c P X E Y U) (he : E' ⊆ E) :
    Move c P X E' Y U :=
  ⟨h.layout, h.fixed, fun _ hk ↦ h.banned _ (he hk), h.stay⟩

lemma Move.swap (hX : Layout c X) (hj : ¬ P i j) (hk : ¬ P i k) (hjE : j ∉ E) (hkE : k ∉ E) :
    Move c P X E (turn X i j k) {j,k} := by
  refine ⟨turn_layout hX _ _ _, turn_fixes (fun _ _ _ ↦ rfl) hj hk, ?_, ?_⟩
  · intro l hl r
    exact turn_other (fun e ↦ hjE (e ▸ hl)) (fun e ↦ hkE (e ▸ hl))
  intro l hl r
  exact turn_other (fun e ↦ hl (Or.inl e)) (fun e ↦ hl (Or.inr e))

variable [Fintype ι]

def Blocked (M : Matroid α) (c : α → ι) (P : ι → ι → Prop) (X : ι → ι → α)
    (E : Set ι) (r : ℕ) : Prop :=
  ∀ Y U, Move c P X E Y U → U.ncard ≤ r → score M Y ≤ score M X

lemma Blocked.best_on (hb : Blocked M c P X E r) (hX : Layout c X)
    (hu : U.ncard ≤ r) (he : ∀ k ∈ U, k ∉ E) :
    Best M c X (fun i l ↦ P i l ∨ l ∉ U) X := by
  refine ⟨hX, fun _ _ _ ↦ rfl, ?_⟩
  intro Y hY hfix
  exact hb Y U ⟨hY, fun _ _ hp ↦ hfix _ _ (Or.inl hp),
    fun k hk i ↦ hfix i k (Or.inr (fun hku ↦ he k hku hk)),
    fun k hk i ↦ hfix i k (Or.inr hk)⟩ hu

lemma Blocked.next (hb : Blocked M c P X E r)
    (h : Move c P X E Y U) (hq : score M X = score M Y)
    {r' : ℕ} (hsize : U.ncard + r' ≤ r) : Blocked M c P Y E r' := by
  intro Z V hz hv
  have he : (U ∪ V).ncard ≤ r :=
    (Set.ncard_union_le _ _).trans ((Nat.add_le_add_left hv _).trans hsize)
  exact (hb Z _ (h.chain hz) he).trans_eq hq

lemma enough_columns (hn : Fintype.card ι = n) (hsize : E.ncard + 3 < n) (j k m : ι) :
    ∃ l ∉ E, l ≠ j ∧ l ≠ k ∧ l ≠ m := by
  by_contra he
  have hsub : Set.univ ⊆ insert j (insert k (insert m E)) := by
    intro l _
    by_cases hj : l = j
    · exact Or.inl hj
    by_cases hk : l = k
    · exact Or.inr (Or.inl hk)
    by_cases hm : l = m
    · exact Or.inr (Or.inr (Or.inl hm))
    exact Or.inr (Or.inr (Or.inr (by_contradiction fun hl ↦ he ⟨l,hl,hj,hk,hm⟩)))
  have hs := Set.ncard_le_ncard hsub
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, hn] at hs
  have := Set.ncard_insert_le j (insert k (insert m E))
  have := Set.ncard_insert_le k (insert m E)
  have := Set.ncard_insert_le m E
  omega

variable [Fintype α]

lemma Blocked.bound (hb : Blocked M c P X E r) (h : Large M P n d) (hX : Layout c X)
    (hr : 4 ≤ r) (hsize : E.ncard + 3 < n) (hjE : j ∉ E) (hkE : k ∉ E) :
    (outside M P X j k).ncard ≤ 3 * d := by
  obtain ⟨m,hmE,hmj,hmk,-⟩ := enough_columns h.rows hsize j k k
  obtain ⟨l,hlE,hlj,hlk,hlm⟩ := enough_columns h.rows hsize j k m
  let U : Set ι := {j,k,l,m}
  let Q := fun i z ↦ P i z ∨ z ∉ U
  have hu : U.ncard ≤ r := by
    have := Set.ncard_insert_le j {k,l,m}
    have := Set.ncard_insert_le k {l,m}
    have := Set.ncard_insert_le l {m}
    have := Set.ncard_singleton m
    change ({j,k,l,m} : Set ι).ncard ≤ r
    omega
  have ht : Best M c X Q X := by
    refine hb.best_on hX hu ?_
    intro z hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hQ : ∀ z ∈ U, {i | Q i z}.ncard ≤ d := by
    intro z hz
    simpa [Q, hz] using h.freeze z
  have hc := h.first_on ht (hQ k (by simp [U])) (hQ l (by simp [U]))
    (hQ m (by simp [U])) hmj hmk hlj hlk hlm
  simpa only [outside, Q, show j ∈ U by simp [U], show k ∈ U by simp [U],
    not_true, or_false] using hc

lemma Blocked.span (hb : Blocked M c P X E r) (h : Large M P n d) (hX : Layout c X)
    (hr : 4 ≤ r) (hsize : E.ncard + 3 < n) (hjE : j ∉ E)
    (hj : ¬ M.IsBase (col X j)) :
    (Set.univ \ M.closure (col X j)).ncard ≤ (E.ncard + 6 * d) * n := by
  refine column_budget hX h.rows _ E ?_
  intro k hk
  let S := {i | ¬ active M X j i} ∪ {i | P i j} ∪ {i | P i k} ∪ outside M P X j k
  have hs : S.ncard ≤ d + d + d + 3 * d :=
    union_bound (union_bound (union_bound (h.inactive hX hj).le (h.freeze j)) (h.freeze k))
      (hb.bound h hX hr hsize hjE hk)
  apply le_trans _ (hs.trans (show d + d + d + 3 * d ≤ 6 * d by omega))
  refine Set.ncard_le_ncard ?_
  intro i hi
  by_cases ha : active M X j i
  · by_cases hj' : P i j
    · exact Or.inl (Or.inl (Or.inr hj'))
    by_cases hk' : P i k
    · exact Or.inl (Or.inr hk')
    exact Or.inr ⟨ha, hi.2, hj', hk'⟩
  exact Or.inl (Or.inl (Or.inl ha))

end Rota.Girth.Pivot
