import Arithmetic.Bases.RepeatedPoints.RotaFullLayerPack
import Arithmetic.Bases.RepeatedPoints.RotaFullDef

/-! Layer selection on the lattice of flats. A layer pays either
in ordinary occurrences or in two disjoint spanning sets of points. -/
noncomputable section
open scoped Classical
namespace Rota.Full
open Girth Set
variable {β ι : Type*} [Fintype β] [Fintype ι] {M : Matroid β}
  {Y F Z U V : Set β} {T : ι → Set β} {c : ℕ}

lemma minimum {γ : Type*} [Fintype γ] {A : Set γ} (h : A.Nonempty) (f : γ → ℕ) :
    ∃ x ∈ A, ∀ y ∈ A, f x ≤ f y := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨z,hz,hm⟩ := Finset.exists_min_image A.toFinset f ⟨x,mem_toFinset.mpr hx⟩
  exact ⟨z,mem_toFinset.mp hz,fun y hy => hm y (mem_toFinset.mpr hy)⟩

lemma loss_anti (T : ι → Set β) : Antitone (loss T) :=
  fun _ _ h => Finset.sum_le_sum fun i _ => ncard_le_ncard (diff_subset_diff_right h)

omit [Fintype β] in
lemma loss_inside (ht : ∀ i, T i ⊆ F) : loss T F = 0 := by
  simp [loss,fun i => diff_eq_empty.mpr (ht i)]

lemma loss_modular (T : ι → Set β) (Y G : Set β) :
    loss T (Y ∩ G) + loss T (Y ∪ G) = loss T Y + loss T G := by
  simp only [loss,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hu : T i \ (Y ∪ G) = (T i \ Y) ∩ (T i \ G) := by ext x; simp; tauto
  rw [diff_inter,hu,ncard_union_add_ncard_inter]

lemma layer_select (hf : Closed M F)
    (hyf : Y ⊂ F) (f : Set β → ℕ) (hc : f F + c * rk M F ≤ f Y + c * rk M Y) :
    ∃ Z, Closed M Z ∧ Y ⊂ Z ∧ Z ⊆ F ∧
      ∀ G, Closed M G → Y ⊆ G → G ⊆ Z → f Z + c * rk M Z ≤ f G + c * rk M G := by
  let A := {G | Closed M G ∧ Y ⊂ G ∧ G ⊆ F}
  have h : A.Nonempty := ⟨F,hf,hyf,Subset.rfl⟩
  obtain ⟨Z,⟨hz,hz',hzf⟩,hp⟩ := minimum h (fun G => f G + c * rk M G)
  refine ⟨Z,hz,hz',hzf,?_⟩
  intro G hg hyg hgz
  by_cases he : G ⊆ Y
  · rw [Subset.antisymm he hyg]
    exact (hp F ⟨hf,hyf,Subset.rfl⟩).trans hc
  exact hp G ⟨hg,⟨hyg,he⟩,hgz.trans hzf⟩

lemma points_at_layer (hm : M.E = univ) (hz : Closed M Z) (hyz : Y ⊆ Z)
    (hc : ∀ G, Closed M G → Y ⊆ G → G ⊆ Z →
      (U \ Z).ncard + 2 * rk M Z ≤ (U \ G).ncard + 2 * rk M G) :
    ∃ P : Bool → Set β, (∀ a, P a ⊆ (U ∩ Z) \ Y) ∧ Disjoint (P false) (P true) ∧
      ∀ a, (P a).ncard ≤ rk M Z - rk M Y ∧ M.closure (Y ∪ P a) = Z := by
  have hp (G) (hg : Closed M G) (hyg : Y ⊆ G) (hgz : G ⊆ Z) :
      Fintype.card Bool * (rk M Z - rk M G) ≤ (((U ∩ Z) \ Y) \ G).ncard := by
    have he : ((U ∩ Z) \ Y) \ G = (U \ G) \ (U \ Z) := by
      ext x
      simp only [mem_diff,mem_inter_iff]
      exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,fun hu => hu.2 h.1.1.2⟩,
        fun h => ⟨⟨⟨h.1.1,Classical.byContradiction fun hx => h.2 ⟨h.1.1,hx⟩⟩,fun hx => h.1.2 (hyg hx)⟩,h.1.2⟩⟩
    have h := ncard_diff_add_ncard_of_subset (show U \ Z ⊆ U \ G from diff_subset_diff_right hgz)
    have h' := hc G hg hyg hgz
    rw [he,Fintype.card_bool]
    omega
  obtain ⟨P,hs,hd,hl⟩ := layer_pack hm hz hyz (diff_subset.trans inter_subset_right) hp
  exact ⟨P,hs,hd (by decide),hl⟩

lemma cost_step (hm : M.E = univ) (T : ι → Set β) (G : Set β) (h : loss T Y + c * rk M Y ≤
    loss T (Y ∩ G) + c * rk M (Y ∩ G)) :
    loss T (M.closure (Y ∪ G)) + c * rk M (M.closure (Y ∪ G)) ≤
      loss T G + c * rk M G := by
  have hs := Nat.mul_le_mul_left c (rank_sub M Y G)
  rw [mul_add,mul_add] at hs
  have hh := loss_modular T Y G
  have hl := loss_anti T (include_cl hm (Y ∪ G))
  rw [rk_closure]
  omega

end Rota.Full
