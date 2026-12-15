import Arithmetic.Bases.Packing.RotaChargePacking

/-!
# A linear row bound in arbitrary rank

The number t bounds the designated entries in each row. The condition
8 t ≤ m is independent of both the ambient rank and the rank of the
designated set. The sharper test retains the total and the rank.
-/
noncomputable section
namespace Rota
open Girth Charge
open scoped Classical

variable {α ι : Type*} [Fintype α] [Fintype ι]
  {M : Matroid α} {T : Set α} {c : α → ι} {t : ℕ}

theorem mixed_rows (M : Matroid α) (c : α → ι) (hc : ∀ i, M.IsBase (fiber c i))
    (T : Set α) (t a q : ℕ)
    (hrow : ∀ i, {x ∈ T | c x = i}.ncard ≤ t) (ha : T.ncard ≤ a * Fintype.card ι)
    (ht : Fintype.card ι + 2*T.ncard + rk M T <
      (Fintype.card ι - ((t-1)+t))*(q+1))
    (hw : 2*a + 1 + q + ((t-1)+t) ≤ Fintype.card ι) :
    ∃ b : α → ι, (∀ j, M.IsBase (fiber b j)) ∧
      (∀ x ∈ T, ∀ y ∈ T, b x = b y → c x = c y → x = y) ∧
      ∀ j, {x ∈ T | b x = j}.ncard ≤ 2*a+1 :=
  SparseRows.rebalance_done M c T a ha (pack hc hrow ha (q := q) ⟨ht,hw⟩)

lemma Charge.total_cap (hrow : ∀ i, {x ∈ T | c x = i}.ncard ≤ t) :
    T.ncard ≤ t * Fintype.card ι := by
  rw [← count_cells T c]
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)).trans_eq
    (by rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_comm])

private lemma ordinary_range {m z r : ℕ} (ht : 0 < t) (hw : 8*t ≤ m) (hz : z ≤ t*m)
    (hr : r ≤ z) : m + 2*z + r < (m-((t-1)+t))*(4*t+1) := by
  have he : m-((t-1)+t)+2*t = m+1 := by omega
  nlinarith only [hr,hz,Nat.mul_le_mul_left t hw,congrArg (fun x => x * t) he,he,ht]

theorem linear_rows (M : Matroid α) (c : α → ι) (hc : ∀ i, M.IsBase (fiber c i))
    (T : Set α) (t : ℕ) (hrow : ∀ i, {x ∈ T | c x = i}.ncard ≤ t)
    (hw : 8*t ≤ Fintype.card ι) :
    ∃ b : α → ι, (∀ j, M.IsBase (fiber b j)) ∧
      (∀ x ∈ T, ∀ y ∈ T, b x = b y → c x = c y → x = y) ∧
      ∀ j, {x ∈ T | b x = j}.ncard ≤ 2*t+1 := by
  have ha := total_cap hrow
  by_cases ht : 0 < t
  · have hr : rk M T ≤ T.ncard :=
      ENat.toNat_le_toNat (M.eRk_le_encard _) (Set.encard_ne_top_iff.mpr (Set.toFinite T))
    exact mixed_rows M c hc T t t (4*t) hrow ha (ordinary_range ht hw ha hr) (by omega)
  have : t = 0 := by omega
  subst t
  have he : T = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (by simpa using ha)
  subst T
  exact ⟨c,hc,by simp,by simp⟩

private lemma low_range {m z r : ℕ} (ht : 0 < t) (hw : 7*t+1 ≤ m) (hz : z ≤ t*m)
    (hr : r ≤ m) : m + 2*z + r < (m-((t-1)+t))*(3*t+1+1) := by
  have he : m-((t-1)+t)+2*t = m+1 := by omega
  nlinarith only [hr,hz,Nat.mul_le_mul_left t hw,congrArg (fun x => x * t) he,he,ht,
    Nat.zero_le (t*t)]

theorem square_rows (M : Matroid α) (c : α → ι) (hc : ∀ i, M.IsBase (fiber c i))
    (T : Set α) (t : ℕ) (hrow : ∀ i, {x ∈ T | c x = i}.ncard ≤ t)
    (hr : M.eRk T ≤ Fintype.card ι) (hw : 7*t+1 ≤ Fintype.card ι) :
    ∃ b : α → ι, (∀ j, M.IsBase (fiber b j)) ∧
      (∀ x ∈ T, ∀ y ∈ T, b x = b y → c x = c y → x = y) ∧
      ∀ j, {x ∈ T | b x = j}.ncard ≤ 2*t+1 := by
  by_cases ht : 0 < t
  · have ha := total_cap hrow
    have hr' : rk M T ≤ Fintype.card ι := by
      simpa [rk] using ENat.toNat_le_toNat hr (ENat.coe_ne_top _)
    exact mixed_rows M c hc T t t (3*t+1) hrow ha (low_range ht hw ha hr') (by omega)
  exact linear_rows M c hc T t hrow (by omega)

end Rota
