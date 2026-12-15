import Arithmetic.Bases.Reserves.RiverProfile

/-! # Two rows cannot carry the cost of all the lost directions -/
noncomputable section
namespace Rota.Girth.River
open Set Matroid Module Submodule Pivot
open scoped Classical

variable {α ι V K : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype α] [Fintype ι]
    {v : α → V} {c : α → ι} {T : Submodule K V}
    {n d : ℕ} {i j : ι} {Q : Set α} {e q : ι → ℕ}

lemma two_rows (hι : Fintype.card ι = n) (hpos : 0 < d) (hbig : 24*d ≤ n)
    (hq : ∑ i, q i ≤ (8*d+1)*n) (he : Budget d (2*d+1) e) :
    ∃ i j, i ≠ j ∧ q i + q j ≤ n ∧ e i + e j ≤ d := by
  let w (i : ι) := q i * (d+1) + e i * n
  let S := {i | 2*w i < n*(d+1)}
  have hw : (∑ i, w i) ≤ (12*d*d + 9*d)*n := by
    have hs : (∑ i, e i) + 1 ≤ 4*d*d := by
      unfold Budget at he
      nlinarith only [he]
    unfold w
    rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul]
    nlinarith only [Nat.mul_le_mul_right (d+1) hq, Nat.mul_le_mul_right n hs]
  have hp : 0 < n := by omega
  have hmany : ¬ S.ncard ≤ 1 := by
    intro h
    have hc := Set.ncard_add_ncard_compl S
    rw [Nat.card_eq_fintype_card,hι] at hc
    have hc' : 24*d ≤ Sᶜ.ncard + 1 := by omega
    have hlow : Sᶜ.ncard*(n*(d+1)) ≤ 2*∑ i, w i := by
      rw [count_sum, Finset.sum_mul,Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : i ∈ Sᶜ
      · have hb : n*(d+1) ≤ 2*w i := le_of_not_gt hi
        simpa [hi] using hb
      simp [hi]
    have hlow' : Sᶜ.ncard*(d+1) ≤ 2*(12*d*d+9*d) := by
      apply Nat.le_of_mul_le_mul_right _ hp
      nlinarith only [hlow,hw]
    nlinarith only [Nat.mul_le_mul_right (d+1) hc',hlow',hpos]
  obtain ⟨i,j,hi,hj,hne⟩ : ∃ i j, i ∈ S ∧ j ∈ S ∧ i ≠ j := by
    by_contra! hn
    exact hmany ((Set.ncard_le_one_iff (s:=S)).mpr (fun {_ _} ↦ hn _ _))
  have hv : w i + w j < n*(d+1) := by
    change 2*w i < n*(d+1) at hi
    change 2*w j < n*(d+1) at hj
    omega
  unfold w at hv
  refine ⟨i,j,hne,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right (c:=d+1) _ (by omega)
    rw [Nat.add_mul]
    omega
  have he' : (e i+e j)*n < (d+1)*n := by
    rw [Nat.add_mul,Nat.mul_comm (d+1)]
    omega
  exact Nat.le_of_lt_succ (lt_of_not_ge (fun h ↦ he'.not_ge (Nat.mul_le_mul_right n h)))

lemma pair_mass (p : Input K v c n d) (hij : i ≠ j)
    (hq : (Regular.part Q c i).ncard + (Regular.part Q c j).ncard ≤ n) :
    n ≤ (pair c Q i j).ncard := by
  have hdis : Disjoint (fiber c i) (fiber c j) :=
    Set.disjoint_left.mpr fun x hi hj ↦ hij ((show c x = i from hi).symm.trans hj)
  have hsub : fiber c i ∪ fiber c j ⊆ pair c Q i j ∪
      (Regular.part Q c i ∪ Regular.part Q c j) := by
    intro x hx
    by_cases hh : x ∈ Q
    · exact Or.inr (hx.imp (fun hi ↦ ⟨hh,hi⟩) (fun hj ↦ ⟨hh,hj⟩))
    exact Or.inl ⟨hx,hh⟩
  have h := (ncard_le_ncard hsub).trans (ncard_union_le _ _)
  rw [ncard_union_eq hdis,p.labels,p.labels] at h
  have hh := ncard_union_le (Regular.part Q c i) (Regular.part Q c j)
  omega

lemma impossible (p : Input K v c n d) (hd : finrank K T + (2*d+1) = n)
    (hq : Q.ncard ≤ (8*d+1)*n) (he : Budget d (2*d+1) e)
    (h : Profile v c Q T e) : False := by
  rw [Regular.count_all _ c] at hq
  obtain ⟨i,j,hij,hq',he'⟩ := two_rows p.rows p.pos p.big hq he
  have hsize := pair_mass p hij hq'
  obtain ⟨S,hS,hc⟩ := Set.exists_subset_card_eq ((Nat.sub_le n d).trans hsize)
  have hl : hull K v S ≤ T ⊔ hull K v (pair c Q i j) :=
    (hull_mono v hS).trans le_sup_right
  have hm := Submodule.finrank_mono hl
  rw [p.girth S hc.le,hc] at hm
  have h' := h i j
  unfold dimAt at h'
  omega

end Rota.Girth.River
