import Arithmetic.Bases.Types.RotaDenseTemplateDef

/-!
# Balanced copies of a coloured set

For each point choose its slots with the least existing load of that colour.
The loads differ by at most one within each colour. No divisibility conditions
are necessary.
-/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Dense
open Repeat

variable {α κ ι : Type*} [DecidableEq α] [DecidableEq κ] [Fintype ι] {t : ℕ}

private lemma least_slots (f : ι → ℕ) (ht : t ≤ Fintype.card ι) :
    ∃ T : Finset ι, T.card = t ∧ ∀ i ∈ T, ∀ j ∉ T, f i ≤ f j := by
  obtain ⟨T,hT,hmin⟩ := exists_min_image (powersetCard t (univ : Finset ι))
    (fun X ↦ ∑ i ∈ X, f i) (powersetCard_nonempty.mpr (by simpa only [card_univ]))
  have hsize := (mem_powersetCard.mp hT).2
  refine ⟨T,hsize,?_⟩
  intro i hi j hj
  have hj' : j ∉ T.erase i := fun h ↦ hj (mem_of_mem_erase h)
  have h := hmin (insert j (T.erase i)) (mem_powersetCard.mpr
    ⟨subset_univ _,by rw [card_insert_of_notMem hj',card_erase_add_one hi,hsize]⟩)
  rw [sum_insert hj',←sum_erase_add _ _ hi] at h
  omega

def load (c : α → κ) (X : Finset α) (u : κ) : ℕ :=
  (X.filter (fun x ↦ c x = u)).card

lemma spread (c : α → κ) (M : Finset α) (ht : t ≤ Fintype.card ι) :
    ∃ P : ι → Finset α, (∀ i, P i ⊆ M) ∧ (∀ x ∈ M, freq P x = t) ∧
      (∀ u i j, load c (P i) u ≤ load c (P j) u + 1) := by
  induction M using Finset.induction_on with
  | empty =>
    exact ⟨fun _ ↦ ∅, fun _ ↦ Subset.rfl, by simp, fun _ _ _ ↦ Nat.le_succ _⟩
  | @insert x M hx ih =>
    obtain ⟨P,hs,hf,hl⟩ := ih
    obtain ⟨T,hT,hmin⟩ := least_slots (fun i ↦ load c (P i) (c x)) ht
    let Q (i : ι) := if i ∈ T then insert x (P i) else P i
    have hpx (i : ι) : x ∉ P i := fun h ↦ hx (hs i h)
    have hmq (i : ι) : x ∈ Q i ↔ i ∈ T := by
      by_cases hi : i ∈ T <;> simp [Q,hi,hpx]
    have hlq (i : ι) (u : κ) : load c (Q i) u =
        load c (P i) u + (if i ∈ T ∧ c x = u then 1 else 0) := by
      have hnx : x ∉ (P i).filter (fun y ↦ c y = u) := fun h ↦ hpx i (mem_filter.mp h).1
      by_cases hi : i ∈ T
      · by_cases hu : c x = u <;>
          simp only [Q,if_pos hi,load,filter_insert,hi,hu,↓reduceIte,and_self,true_and,
            card_insert_of_notMem hnx, add_zero]
      · simp [Q,hi]
    refine ⟨Q,?_,?_,?_⟩
    · intro i
      unfold Q
      split
      · exact insert_subset_insert x (hs i)
      · exact (hs i).trans (subset_insert _ _)
    · intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · unfold freq
        simp_rw [hmq]
        simp only [sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id,hT]
      · have hyx : y ≠ x := fun h ↦ hx (h ▸ hy)
        have hmq' (i : ι) : y ∈ Q i ↔ y ∈ P i := by
          by_cases hi : i ∈ T <;> simp [Q,hi,hyx]
        unfold freq
        simp_rw [hmq']
        exact hf y hy
    · intro u i j
      rw [hlq,hlq]
      have h := hl u i j
      by_cases hu : c x = u
      · subst u
        by_cases hi : i ∈ T
        · by_cases hj : j ∈ T
          · simp only [hi,hj,and_self,↓reduceIte]
            omega
          · have := hmin i hi j hj
            simp only [hi,hj,and_self,false_and,↓reduceIte]
            omega
        · simp only [hi,false_and,↓reduceIte]
          split <;> omega
      · simp [hu,h]

lemma freq_sum {P : ι → Finset α} {M : Finset α} (hs : ∀ i, P i ⊆ M)
    (hf : ∀ x ∈ M, freq P x = t) : ∑ i, (P i).card = t * M.card := by
  have h (i : ι) : (P i).card = ∑ x ∈ M, if x ∈ P i then 1 else 0 := by
    rw [←card_filter,filter_mem_eq_inter,inter_eq_right.mpr (hs i)]
  simp_rw [h]
  rw [sum_comm]
  exact (sum_congr rfl hf).trans (by rw [sum_const,smul_eq_mul,mul_comm])

lemma load_sum (c : α → κ) {P : ι → Finset α} {M : Finset α} (hs : ∀ i, P i ⊆ M)
    (hf : ∀ x ∈ M, freq P x = t) (u : κ) : ∑ i, load c (P i) u = t * load c M u := by
  unfold load
  apply freq_sum (M := M.filter fun x ↦ c x = u)
  · exact fun i ↦ filter_subset_filter _ (hs i)
  · intro x hx
    obtain ⟨hx,hc⟩ := mem_filter.mp hx
    simpa only [freq,mem_filter,hc,and_true] using hf x hx

lemma load_dist (c : α → κ) {P : ι → Finset α} {M : Finset α} (hs : ∀ i, P i ⊆ M)
    (hf : ∀ x ∈ M, freq P x = t)
    (hl : ∀ u i j, load c (P i) u ≤ load c (P j) u + 1) (u : κ) (i : ι) :
    Nat.dist (Fintype.card ι * load c (P i) u) (t * load c M u) ≤ Fintype.card ι := by
  have h1 := sum_le_sum (s := univ) (fun j _ ↦ hl u i j)
  have h2 := sum_le_sum (s := univ) (fun j _ ↦ hl u j i)
  rw [sum_add_distrib,sum_const,sum_const,card_univ,smul_eq_mul,smul_eq_mul,
    mul_one,load_sum c hs hf] at h1
  rw [sum_const,card_univ,smul_eq_mul,mul_add,mul_one,load_sum c hs hf] at h2
  unfold Nat.dist
  omega

end Rota.Dense
