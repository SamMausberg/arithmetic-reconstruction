import Arithmetic.Bases.Reserves.RiverTriangle
import Arithmetic.Bases.Exchanges.RotaTreeCalls
import Arithmetic.Bases.Exchanges.RotaTreeScreen

/-!
# A smaller list of requests

Only screens containing at least three fifths of all labels need a request.
At most twice the girth deficit of such screens occur in any column.
The smaller one-eighth threshold is used to identify flexible helpers.
-/
noncomputable section
namespace Rota.Girth.River
open Set Matroid Pivot
open scoped Classical

variable {α ι : Type*} [Fintype α] [Fintype ι] {M : Matroid α} {c : α → ι}
    {X Y : ι → ι → α} {P : ι → ι → Prop} {n d : ℕ} {j : ι} {H : Set α}

structure Broad (M : Matroid α) (P : ι → ι → Prop) (n d : ℕ) : Prop
    extends Space M P n d d where
  many : 64 * d ≤ n
  labels : Fintype.card α = n^2

def Thin (n : ℕ) (H : Set α) := 5 * H.ncard < 3 * n^2

def demand (M : Matroid α) (X : ι → ι → α) (P : ι → ι → Prop) (n : ℕ)
    (j : ι) (o : Option ι) := request M X P j o ∧ ¬ Thin n (screen M X j o)

omit [Fintype α] in
lemma thin_of_sparse (hs : Sparse n H) : Thin n H := by
  unfold Sparse at hs
  unfold Thin
  omega

omit [Fintype α] [Fintype ι] in
lemma flag_of_demand {o : Option ι} (hd : demand M X P n j o) : flag M X P n j o :=
  ⟨hd.1,mt thin_of_sparse hd.2⟩

lemma Broad.large (h : Broad M P n d) : 64 ≤ n := by
  have := h.size.dpos
  have := h.many
  omega

private lemma incidence {a : ℕ} (R : ι → Set α) (T : Set ι) (h : ∀ x, {i | x ∈ R i}.ncard ≤ d)
    (hs : ∀ i ∈ T, n^2 ≤ a*(R i).ncard) :
    T.ncard * n^2 ≤ a * (Fintype.card α * d) := by
  have hg : ∑ i, (R i).ncard ≤ Fintype.card α * d := by
    simp_rw [count_sum (R _)]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _x : α, d := Finset.sum_le_sum fun x _ ↦ by
        simpa only [count_sum {i | x ∈ R i}, mem_setOf_eq] using h x
      _ = _ := by simp
  rw [← sum_if_mem T]
  refine le_trans ?_ (Nat.mul_le_mul_left a hg)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split
  · exact hs _ ‹_›
  · exact Nat.zero_le _


lemma Broad.dense_count (h : Broad M P n d) (hX : Layout c X) (j : ι) (T : Set ι)
    {a : ℕ} (ha : 1 ≤ a)
    (ht : ∀ i ∈ T, ¬ active M X j i ∧ n^2 + a*n ≤ a*(face M X j i).ncard) :
    T.ncard ≤ a * d := by
  by_cases hb : M.IsBase (col X j)
  · let R (i : ι) := face M X j i \ col X j
    have hR (x : α) : {i | x ∈ R i}.ncard ≤ d := by
      by_cases hx : x ∈ col X j
      · simp [R,hx]
      exact (Set.ncard_le_ncard (fun _ hi ↦ hi.1)).trans (h.toSpace.omissions hb hx)
    have hs (i : ι) (hi : i ∈ T) : n^2 ≤ a*(R i).ncard := by
      have h₂ : face M X j i ⊆ R i ∪ col X j := by
        intro x hx
        by_cases hx' : x ∈ col X j
        · exact Or.inr hx'
        exact Or.inl ⟨hx,hx'⟩
      have h₃ := (Set.ncard_le_ncard h₂).trans (Set.ncard_union_le _ _)
      rw [col,Set.ncard_range_of_injective (layout_inj hX j),Nat.card_eq_fintype_card,h.rows] at h₃
      have hm := (ht i hi).2.trans (Nat.mul_le_mul_left a h₃)
      rw [Nat.mul_add] at hm
      omega
    have hc := incidence R T hR hs
    rw [h.labels,Nat.mul_comm (n^2),← Nat.mul_assoc] at hc
    exact Nat.le_of_mul_le_mul_right hc (pow_pos (by have := h.large; omega) _)
  have hsub : T ⊆ {i | ¬ active M X j i} := fun i hi ↦ (ht i hi).1
  exact ((Set.ncard_le_ncard hsub).trans (h.toSpace.inactive hX hb).le).trans
    (Nat.le_mul_of_pos_left d ha)

lemma Broad.nonflex (h : Broad M P n d) (hX : Layout c X) (j : ι) :
    {i | ¬ flex M X n j i}.ncard ≤ 10*d := by
  apply h.dense_count hX j _ (by decide)
  intro i hi
  have hf : n^2 ≤ 8 * (face M X j i).ncard :=
    le_of_not_gt (fun hh ↦ hi (Or.inr hh))
  have h₄ : 64*n ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ h.large
  exact ⟨fun hh ↦ hi (Or.inl hh),by omega⟩

lemma Broad.count (h : Broad M P n d) (hX : Layout c X) (j : ι)
    {K : Set (Option ι)} (hK : K ⊆ {o | demand M X P n j o}) :
    K.ncard ≤ 2*d := by
  by_cases hb : M.IsBase (col X j)
  · let T := {i | some i ∈ K}
    have ht : K ⊆ some '' T := by
      rintro (_|i) hi
      · exact ((hK hi).1 hb).elim
      exact ⟨i,hi,rfl⟩
    refine ((ncard_le_ncard ht).trans Set.ncard_image_le).trans
      (h.dense_count hX j T (by decide) ?_)
    intro i hi
    have hh := hK (show some i ∈ K from hi)
    have hf : 3*n^2 ≤ 5 * (face M X j i).ncard := le_of_not_gt hh.2
    have h₄ : 64*n ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ h.large
    exact ⟨hh.1.2,by omega⟩
  let T := {i | ¬ active M X j i}
  have ht : K ⊆ insert none (some '' T) := by
    rintro (_|i) hi
    · exact Or.inl rfl
    exact Or.inr ⟨i,(hK hi).1.2,rfl⟩
  have hu := (ncard_le_ncard ht).trans (ncard_insert_le _ _)
  have hv : (some '' T).ncard ≤ T.ncard := Set.ncard_image_le
  have hh : T.ncard < d := h.toSpace.inactive hX hb
  omega

end Rota.Girth.River
