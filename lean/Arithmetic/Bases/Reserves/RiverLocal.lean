import Arithmetic.Bases.LabelledGirth.RotaGirthLocalAverage

/-!
# Transfers with at most twice the girth deficit fixed in each column

This specialization of the local exchange estimates in RotaGirthLocal
uses the same triangle argument, with the smaller numerical assumptions
needed for the vector theorem.
-/
noncomputable section
namespace Rota.Girth.River
open Set Matroid Pivot
open scoped Classical
variable {α ι : Type*} [Fintype α] [Fintype ι] {M : Matroid α} {c : α → ι}
  {A X : ι → ι → α} {P : ι → ι → Prop} {n d f : ℕ} {i j k l m r : ι}

structure Dim (n d f : ℕ) : Prop where
  dpos : 0 < d
  big : 24*d ≤ n
  small : f ≤ 2*d

lemma Dim.coarse (h : Dim n d f) {q : ℕ}
    (hq : q*n ≤ q*(5*d+3*f) + n*(2*d)) : q ≤ 4*d := by
  have hh : 2*(5*d+3*f) ≤ n := by
    have := h.big
    have := h.small
    omega
  apply Nat.le_of_mul_le_mul_right (c:=n) _ (by have := h.dpos; have := h.big; omega)
  nlinarith only [hq, Nat.mul_le_mul_left q hh]

structure Space (M : Matroid α) (P : ι → ι → Prop) (n d f : ℕ) : Prop where
  size : Dim n d f
  rows : Fintype.card ι = n
  ground : M.E = Set.univ
  rank : rk M Set.univ = n
  girth : HighGirth M n d
  freeze : ∀ j, {i | P i j}.ncard ≤ f

omit [Fintype α] in
lemma Space.every (h : Space M P n d f) (x : α) : x ∈ M.E := by
  rw [h.ground]
  exact Set.mem_univ _

omit [Fintype α] in
lemma Space.in_span (h : Space M P n d f) (X : ι → ι → α) (j i : ι) :
    X i j ∈ M.closure (col X j) :=
  M.mem_closure_of_mem (mem_col _ _ _) (fun x _ ↦ h.every x)

omit [Fintype α] in
lemma Space.outside_ne (h : Space M P n d f) {Q : ι → ι → Prop} (hi : i ∈ outside M Q X j k) :
    j ≠ k := by
  rintro rfl
  exact hi.2.1 (h.in_span X _ _)

lemma Space.rank_lt (h : Space M P n d f) (hX : Layout c X)
    (hB : ¬ M.IsBase (col X j)) : rk M (col X j) < n := by
  have hcard : (col X j).ncard = n := by
    rw [col, Set.ncard_range_of_injective (layout_inj hX j), Nat.card_eq_fintype_card, h.rows]
  have hc : (n : ℕ∞) = (col X j).encard := by
    rw [← hcard]; exact (Set.toFinite _).cast_ncard_eq
  by_contra! hge
  have hle : (n : ℕ∞) ≤ M.eRk (col X j) := by rw [← eRk_cast]; exact_mod_cast hge
  have hind : M.Indep (col X j) := by
    apply (Matroid.indep_iff_eRk_eq_encard_of_finite (Set.toFinite _)).mpr
    exact le_antisymm (M.eRk_le_encard _) (hc ▸ hle)
  apply hB
  apply hind.isBase_of_eRk_ge (Set.toFinite _)
  rw [M.eRank_def, h.ground, ← eRk_cast, h.rank]
  exact hle

lemma Space.deficient (h : Space M P n d f) (hX : Layout c X)
    (hB : ¬ M.IsBase (col X j)) : M.Dep (col X j) := by
  have hn := h.rank_lt hX hB
  apply (Matroid.eRk_lt_encard_iff_dep_of_finite (Set.toFinite _) (fun x _ ↦ h.every x)).mp
  rw [← eRk_cast, ← (Set.toFinite (col X j)).cast_ncard_eq, ENat.coe_lt_coe,
    col, Set.ncard_range_of_injective (layout_inj hX j), Nat.card_eq_fintype_card, h.rows]
  exact hn

lemma Space.inactive (h : Space M P n d f) (hX : Layout c X)
    (hB : ¬ M.IsBase (col X j)) : {i | ¬ active M X j i}.ncard < d := by
  obtain ⟨C, hC, hc⟩ := (h.deficient hX hB).exists_isCircuit_subset
  have hg : n - d < C.ncard := lt_of_not_ge (fun he ↦ hc.not_indep (h.girth C he))
  let S := {i | ¬ active M X j i}
  have hsub : C ⊆ (fun i ↦ X i j) '' Sᶜ := by
    intro x hx
    obtain ⟨i, rfl⟩ := hC hx
    refine ⟨i, ?_, rfl⟩
    intro hn
    apply hn
    exact M.closure_mono (Set.diff_subset_diff_left hC)
      (hc.mem_closure_diff_singleton_of_mem hx)
  have hl := (Set.ncard_le_ncard hsub).trans Set.ncard_image_le
  have he := Set.ncard_add_ncard_compl S
  rw [Nat.card_eq_fintype_card, h.rows] at he
  change S.ncard < d
  omega

omit [Fintype α] in
lemma Space.omissions (h : Space M P n d f)
    (hB : M.IsBase (col X j)) {x : α} (hx : x ∉ col X j) :
    {i | x ∈ face M X j i}.ncard ≤ d := by
  let S := {i | x ∈ face M X j i}
  let C := M.fundCircuit x (col X j)
  have hc := hB.fundCircuit_isCircuit (h.every x) hx
  have hg : n - d < C.ncard := lt_of_not_ge (fun he ↦ hc.not_indep (h.girth C he))
  have hxc : x ∈ M.closure (col X j) := by rw [hB.closure_eq]; exact h.every _
  have hsub : C ⊆ insert x ((fun i ↦ X i j) '' Sᶜ) := by
    intro y hy
    rcases M.fundCircuit_subset_insert x (col X j) hy with hxy | ⟨i,rfl⟩
    · exact Or.inl hxy
    refine Or.inr ⟨i, ?_, rfl⟩
    intro hi
    unfold C at hy
    rw [Matroid.fundCircuit_eq_sInter hxc] at hy
    rcases hy with he | he
    · exact hx (he ▸ mem_col X i j)
    have hz : X i j ∈ rest X j i := Set.sInter_subset_of_mem
      (t := rest X j i) (S := {J | J ⊆ col X j ∧ x ∈ M.closure J})
      ⟨rest_sub _ _ _, hi⟩ he
    exact hz.2 rfl
  have hl := (Set.ncard_le_ncard hsub).trans (Set.ncard_insert_le _ _)
  have him : ((fun i ↦ X i j) '' Sᶜ).ncard ≤ (Sᶜ).ncard := Set.ncard_image_le
  have he := Set.ncard_add_ncard_compl S
  rw [Nat.card_eq_fintype_card, h.rows] at he
  change S.ncard ≤ d
  omega

lemma Space.transfer (h : Space M P n d f) {Q : ι → ι → Prop} (hX : Best M c A Q X)
    (hi : i ∈ outside M Q X j k) : Transfer M c A Q X i j k := by
  let Y := turn X i j k
  have hy : Layout c Y := turn_layout hX.layout _ _ _
  have hf : fixes A Q Y := turn_fixes hX.fixed hi.2.2.1 hi.2.2.2
  have hmax := hX.max Y hy hf
  have hs := score_turn M X i (h.outside_ne hi)
  have hj : rk M (col Y j) = rk M (col X j) + 1 := by
    have hr : rk M (col X j) = rk M (rest X j i) :=
      (congrArg (rk M) (col_eq_insert X j i)).trans (rank_mem hi.1)
    have ho : X i k ∉ face M X j i := (active_closure hi.1) ▸ hi.2.1
    rw [hr, turn_col_left hX.layout]
    exact rank_out (h.every _) ho
  have ht : rk M (col Y k) + 1 ≤ rk M (col X k) := by
    change score M Y + _ + _ = _ + rk M (col Y j) + rk M (col Y k) at hs
    omega
  have hn : ¬ active M X k i := by
    intro he
    have hp : rk M (col X k) = rk M (rest X k i) :=
      (congrArg (rk M) (col_eq_insert X k i)).trans (rank_mem he)
    have hlo : rk M (rest X k i) ≤ rk M (col Y k) := by
      rw [turn_col_right hX.layout, ← ENat.coe_le_coe, eRk_cast, eRk_cast]
      exact M.eRk_mono (Set.subset_insert _ _)
    omega
  have hr : rk M (col X k) = rk M (rest X k i) + 1 :=
    (congrArg (rk M) (col_eq_insert X k i)).trans (rank_out (h.every _) hn)
  have hb : X i j ∈ face M X k i := by
    by_contra ho
    have he : rk M (col Y k) = rk M (rest X k i) + 1 :=
      (congrArg (rk M) (turn_col_right hX.layout i j k)).trans (rank_out (h.every _) ho)
    omega
  have hr' : rk M (col Y k) = rk M (rest X k i) :=
    (congrArg (rk M) (turn_col_right hX.layout i j k)).trans (rank_mem hb)
  have he : score M X = score M Y := by
    change score M Y + _ + _ = _ + rk M (col Y j) + rk M (col Y k) at hs
    omega
  exact ⟨hX, ⟨hy, hf, fun Z hz hfix ↦ (hX.max Z hz hfix).trans_eq he⟩, hn, hb⟩

lemma Space.base_of_many (h : Space M P n d f) {Q : ι → ι → Prop} (hX : Best M c A Q X)
    (hq : d ≤ (outside M Q X j k).ncard) : M.IsBase (col X k) := by
  by_contra hb
  have hsub : outside M Q X j k ⊆ {i | ¬ active M X k i} :=
    fun _ hi ↦ (h.transfer hX hi).essential
  exact (h.inactive hX.layout hb).not_ge (hq.trans (Set.ncard_le_ncard hsub))


end Rota.Girth.River
