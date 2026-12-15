import Arithmetic.Bases.LabelledGirth.RotaGirthPlantDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From a local obstruction to a hyperplane in the planted flat

The quotient basis planted in a column prevents a proper flat containing
that column's frozen labels from containing the whole planted flat.
Extending their intersection one rank at a time gives the desired relative
hyperplane. Its complement has enough available labels by the spread
condition, or directly by girth if the relative hyperplane has low rank.
-/

noncomputable section
namespace Rota.Girth

open Set Matroid

variable {α ι : Type*} [Fintype α] [Fintype ι]
  {n d a b p s₀ : ℕ} {t : ℝ} {M : Matroid α} {c : α → ι}

/-- Extend a closed set to a relative hyperplane in a larger flat. -/
lemma extend_to_relative_hyperplane (hM : M.E = Set.univ) {F G : Set α}
    (hF : Closed M F) (hG : Closed M G) (hGF : G ⊂ F) :
    ∃ H, G ⊆ H ∧ H ⊆ F ∧ Closed M H ∧ rk M H + 1 = rk M F := by
  suffices this_aux : ∀ l : ℕ, ∀ U : Set α, Closed M U → U ⊆ F → rk M U + l + 1 = rk M F →
      ∃ H, U ⊆ H ∧ H ⊆ F ∧ Closed M H ∧ rk M H + 1 = rk M F by
    have := rk_strict_of_closed hM hG hGF
    exact this_aux (rk M F - rk M G - 1) G hG hGF.1 (by omega)
  intro l
  induction l with
  | zero =>
    exact fun U hU hUF he ↦ ⟨U, Set.Subset.rfl, hUF, hU, by simpa using he⟩
  | succ l ih =>
    intro U hU hUF he
    have hn : ¬ F ⊆ U := by
      intro hsub
      have := rk_mono M hsub
      omega
    obtain ⟨x, hxF, hxU⟩ := Set.not_subset.mp hn
    have hx : x ∈ M.E \ M.closure U :=
      ⟨by simp [hM], by rwa [show M.closure U = U from hU]⟩
    have hV : M.closure (insert x U) ⊆ F :=
      (M.closure_mono (Set.insert_subset hxF hUF)).trans (le_of_eq hF)
    have hh : rk M (M.closure (insert x U)) + l + 1 = rk M F := by
      rw [rk_closure_insert_of_notMem hx]
      omega
    obtain ⟨H,hVH,hh'⟩ := ih _ (closed_closure _ _) hV hh
    exact ⟨H, (Set.subset_insert x U).trans
      ((M.subset_closure _ (by simp [hM])).trans hVH), hh'⟩

omit [Fintype ι] in
private lemma planted_escape (hM : M.E = Set.univ) (hr : rk M Set.univ = n)
    (D : PlantedData n d a p M c) (j : ι) {K : Set α}
    (hc : Closed M K) (hk : rk M K < n) (hp : ∀ i, D.P i j → D.A i j ∈ K) :
    ¬ D.F j ⊆ K := by
  intro hf
  let B := {x | ∃ i, D.P i j ∧ D.A i j = x}
  have hB : B ⊆ K := by
    rintro _ ⟨i,hi,rfl⟩
    exact hp i hi
  have hs : M.Spanning (B ∪ D.F j) :=
    ((Matroid.contract_spanning_iff (by simp [hM] : D.F j ⊆ M.E)).mp
      (D.planted j).spanning).1
  have hle : M.E ⊆ K :=
    hs.closure_eq.symm.trans_subset
      ((M.closure_mono (Set.union_subset hB hf)).trans (le_of_eq hc))
  rw [hM] at hle
  exact hk.not_ge (hr.symm.trans_le (rk_mono M hle))

private lemma available_low_rank (params : Params n d a b p s₀ t)
    (hg : HighGirth M n d) {F H Z : Set α}
    (hsize : a * (F \ Z).ncard + 3 * n ^ 2 ≥ a * n ^ 2)
    (hlow : rk M H < n - d) : p ≤ ((F \ H) \ Z).ncard := by
  have hc : H.ncard < n - d := by
    by_contra! hn
    obtain ⟨U,hU,hu⟩ := Set.exists_subset_card_eq hn
    have hr := rk_of_indep (hg U hu.le)
    exact hlow.not_ge (hu.symm.trans_le (hr.symm.trans_le (rk_mono M hU)))
  have hsub : F \ Z ⊆ ((F \ H) \ Z) ∪ H := by
    rintro x ⟨hx, hz⟩
    by_cases hh : x ∈ H
    · exact Or.inr hh
    exact Or.inl ⟨⟨hx, hh⟩, hz⟩
  have hh := (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
  suffices h : p + n ≤ (F \ Z).ncard by omega
  have hd := params.d_pos
  have ha := params.a_ge
  have han : a ≤ n :=
    (Nat.le_mul_of_pos_right a hd).trans
      ((show a * d ≤ 100 * a * d by rw [Nat.mul_assoc]; omega).trans params.big)
  have hp : a * p ≤ n ^ 2 :=
    (Nat.mul_le_mul_right p (Nat.le_mul_of_pos_right a hd)).trans params.reserve
  have h₁ : a * n ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right n han
  have h₂ : 5 * n ^ 2 ≤ a * n ^ 2 := Nat.mul_le_mul_right _ (by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < a by omega)
  rw [Nat.mul_add]
  omega

private lemma cutoff_bounds (params : Params n d a b p s₀ t) {m s : ℕ}
    (hm : a * m ≤ (2 * a + 20) * d * n) :
    m ≤ s₀ ∧ (s₀ < s → a * m + s ≤ a * s) := by
  have hs (x : ℕ) (hx : s₀ < x) : (2 * a + 40) * d * n < a * x :=
    params.cutoff'.trans_le (Nat.mul_le_mul_left a hx)
  have ha := params.a_ge
  constructor
  · by_contra! he
    exact (hs m he).not_ge (hm.trans
      (Nat.mul_le_mul_right n (Nat.mul_le_mul_right d (by omega))))
  intro hx
  by_cases hsmall : s ≤ 20 * d * n
  · have hb := hs s hx
    nlinarith only [hb, hsmall, hm]
  have hb := Nat.mul_le_mul_left a (lt_of_not_ge hsmall).le
  have hc := Nat.mul_le_mul_right (d*n) ha
  have he := Nat.mul_le_mul_right s ha
  nlinarith only [hm, hb, hc, he]

theorem failure (hlocal : LocalAssertion α ι) (params : Params n d a b p s₀ t)
    (hι : Fintype.card ι = n) (hα : Fintype.card α = n^2) (hM : M.E = Set.univ)
    (hr : rk M Set.univ = n) (hg : HighGirth M n d)
    (hc : ∀ i, M.IsBase {x | c x = i}) (D : PlantedData n d a p M c)
    (R : ι → ι → Prop) (hR : ∀ i j, D.P i j → R i j)
    (hthin : ∀ j, a * {i | R i j}.ncard ≤ 3 * n) (hno : ¬ Solved M c) :
    ∃ (j : ι) (H : Set α), let Y := (D.F j \ H) \ D.Z j;
      H ⊆ D.F j ∧ Closed M H ∧ rk M H + 1 = rk M (D.F j) ∧ p ≤ Y.ncard ∧
      (∀ i, R i j → D.A i j ∉ Y) ∧ (Y ∩ movable D.A R j).ncard ≤ s₀ ∧
      (s₀ < Y.ncard → a * (Y ∩ movable D.A R j).ncard + Y.ncard ≤ a * Y.ncard) := by
  obtain ⟨j,K,hK,hrK,hf,hm⟩ :=
    hlocal n d a M c D.A R params.d_pos params.a_ge params.big hι hα hM hr hg hc
      D.layout hthin hno
  have hne := planted_escape hM hr D j hK hrK (fun i hi ↦ hf i (hR i j hi))
  have hss : D.F j ∩ K ⊂ D.F j :=
    ⟨Set.inter_subset_left, fun h ↦ hne (h.trans Set.inter_subset_right)⟩
  obtain ⟨H,hKH,hHF,hH,hrH⟩ := extend_to_relative_hyperplane hM (D.closed j)
    (closed_inter hM (D.closed j) hK) hss
  let Y := (D.F j \ H) \ D.Z j
  have houtside : ∀ x ∈ Y, x ∉ K := fun _ hx hk ↦ hx.1.2 (hKH ⟨hx.1.1, hk⟩)
  have hsub : Y ∩ movable D.A R j ⊆ movable D.A R j \ K :=
    fun _ hx ↦ ⟨hx.2, houtside _ hx.1⟩
  have hm' := (Nat.mul_le_mul_left a (Set.ncard_le_ncard hsub)).trans hm
  refine ⟨j, H, hHF, hH, hrH, ?_, ?_, cutoff_bounds params hm'⟩
  · by_cases hh : n - d ≤ rk M H
    · have he : rk M (D.F j) - rk M H = 1 := by omega
      simpa only [he, Nat.mul_one] using D.spread j H hHF hH hh
    exact available_low_rank params hg (D.size j) (lt_of_not_ge hh)
  intro i hi hy
  exact houtside _ hy (hf i hi)

end Rota.Girth
