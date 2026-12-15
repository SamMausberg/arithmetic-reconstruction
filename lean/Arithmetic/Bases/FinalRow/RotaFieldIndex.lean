import Arithmetic.Bases.FinalRow.RotaFieldLaw

/-!
# Five-element counting and levels
-/
open Finset
open scoped Classical

noncomputable section
namespace Rota.Field5

theorem card5 : #(univ : Finset Idx) = 5 := by simp

theorem card_le5 (S : Finset Idx) : #S ≤ 5 := by
  simpa using card_le_univ S

theorem card_compl5 (S : Finset Idx) : #Sᶜ + #S = 5 := by
  simp

theorem overlap_bound (S T : Finset Idx) : #S + #T ≤ #(S ∩ T) + 5 := by
  have h := card_inter_add_card_union S T
  have hc := card_le5 (S ∪ T)
  omega

theorem inter_of_sum {S T : Finset Idx} (h : 5 < #S + #T) : ∃ i ∈ S, i ∈ T := by
  have he := overlap_bound S T
  obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < #(S ∩ T))
  exact ⟨i, mem_inter.mp hi⟩

theorem avoid_pair {S : Finset Idx} (h : 3 ≤ #S) (i j : Idx) :
    ∃ k ∈ S, k ≠ i ∧ k ≠ j := by
  have hp : #({i, j} : Finset Idx) ≤ 2 :=
    (card_insert_le i {j}).trans (by simp)
  obtain ⟨k, hk, he⟩ := exists_mem_notMem_of_card_lt_card (hp.trans_lt h)
  exact ⟨k, hk, by simpa using he⟩

theorem card_three_of {i j k : Idx} (hi : i ≠ j) (hj : i ≠ k) (hk : j ≠ k) :
    #({i, j, k} : Finset Idx) = 3 :=
  card_eq_three.mpr ⟨i, j, k, hi, hj, hk, rfl⟩

theorem card_three_le {S : Finset Idx} {i j k : Idx} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : 3 ≤ #S := by
  rw [← card_three_of hij hik hjk]
  exact card_le_card (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk)))

theorem five_split {i j k : Idx} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ l m : Idx, l ≠ m ∧ l ≠ i ∧ l ≠ j ∧ l ≠ k ∧ m ≠ i ∧ m ≠ j ∧ m ≠ k ∧
      ({i, j, k} : Finset Idx)ᶜ = {l, m} := by
  have hc : #({i, j, k} : Finset Idx)ᶜ = 2 := by
    rw [card_compl, Fintype.card_fin, card_three_of hij hik hjk]
  obtain ⟨l, m, hlm, he⟩ := card_eq_two.mp hc
  have hl : l ∈ ({i, j, k} : Finset Idx)ᶜ := by simp [he]
  have hm : m ∈ ({i, j, k} : Finset Idx)ᶜ := by simp [he]
  simp only [mem_compl, mem_insert, mem_singleton, not_or] at hl hm
  exact ⟨l, m, hlm, hl.1, hl.2.1, hl.2.2, hm.1, hm.2.1, hm.2.2, he⟩

variable {K : Type*}

def level (z : Vec K) (p : K) := univ.filter (fun i ↦ z i = p)

def Major (z : Vec K) (p : K) := 3 ≤ #(level z p)

def Four (z : Vec K) (p : K) := 4 ≤ #(level z p)

@[simp] theorem mem_level {z : Vec K} {p : K} {i : Idx} : i ∈ level z p ↔ z i = p := by
  simp [level]

theorem level_le {z : Vec K} {p : K} {S : Finset Idx} (h : ∀ i ∈ S, z i = p) :
    #S ≤ #(level z p) :=
  card_le_card (fun i hi ↦ mem_level.mpr (h i hi))

theorem Major.unique {z : Vec K} {p q : K} (hp : Major z p) (hq : Major z q) : p = q := by
  unfold Major at hp hq
  obtain ⟨i, hi, hi'⟩ := inter_of_sum (by omega : 5 < #(level z p) + #(level z q))
  exact (mem_level.mp hi).symm.trans (mem_level.mp hi')

theorem Four.major {z : Vec K} {p : K} (hp : Four z p) : Major z p := le_trans (by decide) hp

theorem Four.off {z : Vec K} {p : K} (hp : Four z p) :
    ∃ i : Idx, ∀ j, j ≠ i → z j = p := by
  by_cases he : ∀ i, z i = p
  · exact ⟨0, fun j _ ↦ he j⟩
  push Not at he
  obtain ⟨i, hi⟩ := he
  refine ⟨i, ?_⟩
  have hc := card_compl5 (level z p)
  unfold Four at hp
  have hs : #(level z p)ᶜ ≤ 1 := by omega
  intro j hj
  by_contra hn
  exact hj (card_le_one_iff.mp hs (by simp [hn]) (by simp [hi]))

theorem four_of_off {z : Vec K} {p : K} {i : Idx} (h : ∀ j, j ≠ i → z j = p) :
    Four z p := by
  have he := level_le (S := univ.erase i) (z := z) (p := p)
    (fun j hj ↦ h j (ne_of_mem_erase hj))
  simpa [Four, card_erase_of_mem] using he

variable [Field K]

theorem total_complement {z : Vec K} {i j k l m : Idx}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hlm : l ≠ m)
    (he : ({i, j, k} : Finset Idx)ᶜ = {l, m}) :
    Two.total z = z i + z j + z k + (z l + z m) := by
  have hh := sum_add_sum_compl ({i, j, k} : Finset Idx) z
  rw [he] at hh
  simp only [sum_insert (by simp [hij, hik] : i ∉ ({j, k} : Finset Idx)),
    sum_insert (by simp [hjk] : j ∉ ({k} : Finset Idx)),
    sum_insert (by simp [hlm] : l ∉ ({m} : Finset Idx)), sum_singleton] at hh
  unfold Two.total
  rw [← hh]
  ring

namespace Two

theorem total_off (h2 : (2 : K) = 0) {z : Vec K} {i : Idx} {p : K}
    (h : ∀ j, j ≠ i → z j = p) : total z = z i := by
  have he : (∑ j ∈ univ.erase i, z j) = ∑ _ ∈ (univ.erase i : Finset Idx), p :=
    sum_congr rfl (fun j hj ↦ h j (ne_of_mem_erase hj))
  unfold total
  rw [← sum_erase_add _ _ (mem_univ i), he, sum_const, card_erase_of_mem (mem_univ i), card5,
    nsmul_eq_mul]
  change (↑(4 : ℕ) : K) * p + z i = z i
  push_cast
  linear_combination 2 * p * h2

theorem total_two_off (h2 : (2 : K) = 0) {z : Vec K} {i j : Idx} {p : K}
    (hij : i ≠ j) (h : ∀ k, k ≠ i → k ≠ j → z k = p) :
    total z = z i + z j + p := by
  have hj : j ∈ (univ.erase i : Finset Idx) := by simp [hij.symm]
  let I := (univ.erase i).erase j
  have he : (∑ k ∈ I, z k) = ∑ _ ∈ I, p :=
    sum_congr rfl (fun k hk ↦ h k (ne_of_mem_erase (mem_of_mem_erase hk)) (ne_of_mem_erase hk))
  have hI : #I = 3 := by
    rw [show I = (univ.erase i).erase j from rfl, card_erase_of_mem hj,
      card_erase_of_mem (mem_univ i), card5]
  unfold total
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ hj, he, sum_const, hI, nsmul_eq_mul]
  norm_num
  linear_combination p * h2

end Two
end Rota.Field5
