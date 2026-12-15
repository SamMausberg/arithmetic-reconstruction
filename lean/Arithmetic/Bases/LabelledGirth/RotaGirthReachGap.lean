import Arithmetic.Bases.LabelledGirth.RotaGirthReachTrace
import Arithmetic.Bases.LabelledGirth.RotaGirthPowerEnd
import Arithmetic.Bases.LabelledGirth.RotaGirthPowerMass

/-!
# The gap inequality for a column

Every witness contains the frozen quotient labels of its own column. Its
intersection with that column's planted flat therefore costs at least one unit
of relative rank per witness. All exterior labels outside the ignored set can
be counted in the original array, from the exceptional columns or next marks.
-/
noncomputable section
namespace Rota.Girth
namespace ReachData

variable {α ι : Type*} [Fintype α] [Fintype ι] {n d T t p : ℕ}
    {M : Matroid α} {c : α → ι} {D : PlantedData n d 4 p M c}
    (R : ReachData n d T M c D.A D.P)

omit [Fintype α] in
lemma upper_gap (hι : Fintype.card ι = n) (j : ι) {Y : Set α} {E : Set ι}
    (h : R.Trace t j (R.W t j) Y E) {B : ℕ} (hB : ∀ l, (R.W (t+1) l).ncard ≤ B) :
    ((D.F j \ Y) \ D.Z j).ncard ≤ (2^(T+3) * R.load t j + 2*B) * n := by
  let U := (D.F j \ Y) \ D.Z j
  have hc (l : ι) (hl : l ∉ E) : {i | R.X i l ∈ U}.ncard ≤ 2*B := by
    have hsub : {i | R.X i l ∈ U} ⊆ R.W (t+1) j ∪ R.W (t+1) l := by
      intro i hi
      have hfl : ¬ D.P i l := by
        intro hp
        exact hi.2 ((R.fixed i l hp).symm ▸ D.labelled i l hp j)
      have hfj : ¬ D.P i j := fun hp ↦ hi.2 (D.forbidden i j hp _ (R.layout.2 i l))
      exact (h.cover i l hi.1.2 hfl hfj).resolve_left hl
    rw [two_mul]
    exact (Set.ncard_le_ncard hsub).trans (Pivot.union_bound (hB j) (hB l))
  exact (Pivot.column_budget R.layout hι U E hc).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right h.budget _))

private lemma ample (hd : 0 < d) (h₂ : 1000*2^(T+3)*(d+T+1) ≤ n) :
    4 * (n + (2^(T+3) * (10*d) + 2*(9*d))*n) ≤ n^2 := by
  have hK : 1 ≤ 2^(T+3) := by exact Nat.succ_le_of_lt (by positivity)
  have h₀ : 4 * (1 + (2^(T+3) * (10*d) + 2*(9*d))) ≤ n := by
    nlinarith only [hd, h₂, Nat.mul_le_mul_right d hK,
      Nat.mul_le_mul_right T hK, hK]
  rw [sq]
  convert Nat.mul_le_mul_right n h₀ using 1
  ring

lemma high (hd : 0 < d) (h₂ : 1000*2^(T+3)*(d+T+1) ≤ n)
    (hι : Fintype.card ι = n) (hg : HighGirth M n d) (ht : t < T)
    (j : ι) {Y : Set α} {E : Set ι} (h : R.Trace t j (R.W t j) Y E) :
    n - d ≤ rk M (D.F j ∩ Y) := by
  have hu := R.upper_gap hι j h (R.bound (t+1) ht)
  have hfull := R.load_bound hd ht.le j
  have he := Nat.mul_le_mul_right n
    (Nat.add_le_add_right (Nat.mul_le_mul_left (2^(T+3)) hfull) (2*(9*d)))
  have hcov : D.F j \ D.Z j ⊆ (D.F j ∩ Y) ∪ ((D.F j \ Y) \ D.Z j) := by
    intro x hx
    by_cases hY : x ∈ Y
    · exact Or.inl ⟨hx.1,hY⟩
    exact Or.inr ⟨⟨hx.1,hY⟩,hx.2⟩
  have hc := (Set.ncard_le_ncard hcov).trans (Set.ncard_union_le _ _)
  have hn : n ≤ (D.F j ∩ Y).ncard := by
    have hs := ample hd h₂
    have hc' := D.size j
    omega
  obtain ⟨U,hU,hu⟩ := Set.exists_subset_card_eq ((Nat.sub_le n d).trans hn)
  rw [← hu, ← rk_of_indep (hg U hu.le)]
  exact rk_mono M hU

lemma lower_gap (hd : 0 < d) (h₂ : 1000*2^(T+3)*(d+T+1) ≤ n)
    (hι : Fintype.card ι = n) (hM : M.E = Set.univ) (hr : rk M Set.univ = n)
    (hg : HighGirth M n d) (ht : t < T)
    (j : ι) {Y : Set α} {E : Set ι} (h : R.Trace t j (R.W t j) Y E) :
    p * R.load t j ≤ ((D.F j \ Y) \ D.Z j).ncard := by
  have hf : ∀ i, D.P i j → D.A i j ∈ Y := by
    intro i hi
    rw [← R.fixed i j hi]
    exact h.planted i hi
  have hsub := Power.submodular M (D.F j) Y
  rw [Power.spanning hM hr D j hf] at hsub
  have hl : R.load t j ≤ rk M (D.F j) - rk M (D.F j ∩ Y) := by
    have := h.rank
    unfold load
    omega
  have hsp := D.spread j (D.F j ∩ Y) Set.inter_subset_left
    (closed_inter hM (D.closed j) h.closed) (R.high hd h₂ hι hg ht j h)
  refine ((Nat.mul_le_mul_left p hl).trans hsp).trans (Set.ncard_le_ncard ?_)
  exact fun _ hx ↦ ⟨⟨hx.1.1,fun hy ↦ hx.1.2 ⟨hx.1.1,hy⟩⟩,hx.2⟩

lemma gap (hd : 0 < d) (h₂ : 1000*2^(T+3)*(d+T+1) ≤ n)
    (hι : Fintype.card ι = n) (hM : M.E = Set.univ) (hr : rk M Set.univ = n)
    (hg : HighGirth M n d) (ht : t < T) (j : ι)
    {B : ℕ} (hB : ∀ l, (R.W (t+1) l).ncard ≤ B) :
    p * R.load t j ≤ (2^(T+3) * R.load t j + 2*B) * n := by
  obtain ⟨Y,E,h⟩ := R.trace hM hr ht j
  exact (R.lower_gap hd h₂ hι hM hr hg ht j h).trans (R.upper_gap hι j h hB)

end ReachData
end Rota.Girth
