import Arithmetic.Bases.RepeatedPoints.RotaFullLayer

/-! Extract two disjoint sets that preserve large cut bounds when
each set in turn is contracted. -/
noncomputable section
open scoped Classical
namespace Rota.Full
open Girth Set

variable {β ι : Type*} [Fintype β] [Fintype ι] {M : Matroid β}
  {Y F Z U V : Set β} {T : ι → Set β} {b c a : ℕ}

def Defense (M : Matroid β) (T : ι → Set β) (U Y F : Set β) (c : ℕ) :=
  ∃ P : Bool → Set β, (∀ i, P i ⊆ U \ Y) ∧ Disjoint (P false) (P true) ∧
    (∀ i, (P i).ncard ≤ rk M F - rk M Y) ∧
    ∀ i G, Closed M G → Y ⊆ G → G ⊆ F → P i ⊆ G → c * rk M F ≤ loss T G + c * rk M G

lemma Defense.lower (hm : M.E = univ) (hf : Closed M F)
    (hz : Closed M Z) (hzy : Y ⊆ Z) (hzf : Z ⊆ F)
    (hc : ∀ G, Closed M G → Y ⊆ G → G ⊆ Z →
      loss T Z + c * rk M Z ≤ loss T G + c * rk M G)
    (h : Defense M T U Z F c) : Defense M T U Y F c := by
  obtain ⟨P,hs,hd,hn,hp⟩ := h
  refine ⟨P,fun i => (hs i).trans (diff_subset_diff_right hzy),hd,
    fun i => (hn i).trans (Nat.sub_le_sub_left (rk_mono M hzy) _),?_⟩
  intro i G hg hyg hgf hi
  have hl := hc (Z ∩ G) (closed_inter hm hz hg) (subset_inter hzy hyg) inter_subset_left
  have ht := include_cl hm (Z ∪ G)
  exact (hp i (M.closure (Z ∪ G)) (closed_closure _ _) (subset_union_left.trans ht)
    (close_le hf (union_subset hzf hgf)) (hi.trans (subset_union_right.trans ht))).trans
      (cost_step hm _ _ hl)

lemma Defense.extend (hyz : Y ⊆ Z) (hzf : Z ⊆ F)
    (Q : Bool → Set β) (hs : ∀ i, Q i ⊆ (U ∩ Z) \ Y) (hd : Disjoint (Q false) (Q true))
    (hn : ∀ i, (Q i).ncard ≤ rk M Z - rk M Y ∧ M.closure (Y ∪ Q i) = Z)
    (h : Defense M T U Z F c) : Defense M T U Y F c := by
  obtain ⟨P,hp,hd',hn',ht⟩ := h
  have hdis (a b : Bool) : Disjoint (P a) (Q b) :=
    disjoint_left.mpr (fun _ hi hj => (hp _ hi).2 (hs _ hj).1.2)
  refine ⟨fun i => P i ∪ Q i,?_,?_,?_,?_⟩
  · intro i
    exact union_subset ((hp i).trans (diff_subset_diff_right hyz))
      (fun _ hi => ⟨(hs _ hi).1.1,(hs _ hi).2⟩)
  · exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hd',hdis _ _⟩,
      disjoint_union_right.mpr ⟨(hdis _ _).symm,hd⟩⟩
  · intro i
    apply (ncard_union_le _ _).trans
    have := hn' i
    have := (hn i).1
    have := rk_mono M hyz
    have := rk_mono M hzf
    omega
  intro i G hg hyg hgf hi
  rw [union_subset_iff] at hi
  have hzg : Z ⊆ G := (hn i).2 ▸ close_le hg (union_subset hyg hi.2)
  exact ht i G hg hzg hgf hi.1

lemma choose_points {q u t : ℕ} (hb : 0 < b) (hc : 2*b ≤ c)
    (h : 2*c*q ≤ t + b*u) (ht : ¬ c*q ≤ t) : 2*q ≤ u := by
  apply Nat.le_of_mul_le_mul_left _ hb
  have hh := Nat.mul_le_mul_right q hc
  rw [← mul_assoc,mul_comm b 2]
  rw [mul_assoc 2] at h
  omega

theorem protection (hm : M.E = univ) (hf : Closed M F)
    (ht : ∀ i, T i ⊆ F) (hu : U ⊆ F) (hb : 0 < b) (hc : 2*b ≤ c)
    (hcut : ∀ G, Closed M G → G ⊆ F → a ≤ rk M G →
      2*c*(rk M F - rk M G) ≤ loss T G + b * (U \ G).ncard)
    {Y : Set β} (hy : Closed M Y) (hyf : Y ⊆ F) (ha : a ≤ rk M Y) :
    Defense M T U Y F c := by
  by_cases hfy : F ⊆ Y
  · obtain rfl := Subset.antisymm hfy hyf
    exact ⟨fun _ => ∅,fun _ => empty_subset _,by simp,by simp,fun i G hg hfg hgf _ =>
      (Nat.mul_le_mul_left _ (rk_mono M hfg)).trans (Nat.le_add_left _ _)⟩
  have hyf' : Y ⊂ F := ⟨hyf,hfy⟩
  by_cases hpay : c*(rk M F - rk M Y) ≤ loss T Y
  · have hh : loss T F + c * rk M F ≤ loss T Y + c * rk M Y := by
      rw [loss_inside ht]
      rw [Nat.mul_sub] at hpay
      omega
    obtain ⟨Z,hz,hyz,hzf,hh'⟩ := layer_select hf hyf' (loss T) hh
    have hi := protection hm hf ht hu hb hc hcut hz hzf (ha.trans (rk_mono M hyz.subset))
    exact hi.lower hm hf hz hyz.subset hzf hh'
  have hp := choose_points hb hc (hcut Y hy hyf ha) hpay
  have hh : (U \ F).ncard + 2 * rk M F ≤ (U \ Y).ncard + 2 * rk M Y := by
    rw [diff_eq_empty.mpr hu,ncard_empty]
    omega
  obtain ⟨Z,hz,hyz,hzf,hh'⟩ := layer_select hf hyf' (fun G => (U \ G).ncard) hh
  obtain ⟨Q,hs,hd,hn⟩ := points_at_layer hm hz hyz.subset hh'
  have hi := protection hm hf ht hu hb hc hcut hz hzf (ha.trans (rk_mono M hyz.subset))
  exact hi.extend hyz.subset hzf Q hs hd hn
termination_by rk M F - rk M Y
decreasing_by
  all_goals
    have := rk_strict_of_closed hm hy hyz
    have := rk_mono M hzf
    omega

end Rota.Full
