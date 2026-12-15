import Arithmetic.Bases.RepeatedPoints.RotaFullRectTriangle

/-!
# Completing a thin request

If changing a donor column loses rank, the new span lies in its
deletion screen. The triangle argument recovers the lost rank there.
-/
noncomputable section
namespace Rota.Girth.Rect
open Set Matroid Pivot Route
open scoped Classical

variable {α β ι : Type*} {M : Matroid α} {c : α → ι} {p : α → β}
    {X Y Z U V B : ι → ι → α} {P Q : ι → ι → Prop} {n d b : ℕ}
    {i j k l m a r s t : ι} {S T E A C : Set ι} {H Δ : Set α} {x y z : α}
    {o : Option ι}

variable [Fintype α] [Fintype ι]

namespace Room

variable (h : Room M c p P B Δ A C n d b)
include h

lemma drop (hcov : p '' rest X l i ⊆ p '' col Z l)
    (hd : rk M (col Z l) < rk M (col X l)) :
    rk M (col Z l)+1 = rk M (col X l) ∧ ¬ active M X l i ∧
      ¬ M.IsBase (col Z l) ∧ M.closure (col Z l) = face M X l i := by
  have hsub := h.closure_sub hcov
  have hle : rk M (rest X l i) ≤ rk M (col Z l) := by
    simpa only [rk_closure] using rk_mono M hsub
  have hi : ¬ active M X l i := by
    intro he
    have hr : rk M (col X l) = rk M (rest X l i) :=
      (congrArg (rk M) (col_eq_insert _ _ _)).trans (rank_mem he)
    omega
  have hinc : rk M (col X l) = rk M (rest X l i) + 1 :=
    (congrArg (rk M) (col_eq_insert _ _ _)).trans (rank_out (h.every _) hi)
  refine ⟨by omega,hi,?_,?_⟩
  · intro hb
    have htop : rk M (col Z l) = rk M Set.univ := by
      rw [← rk_closure M (col Z l),hb.closure_eq,h.ground]
    exact hd.not_ge ((rk_mono M (Set.subset_univ _)).trans_eq htop.symm)
  · refine Set.Subset.antisymm ?_ hsub
    by_contra hn
    have hs := rk_strict_of_closed h.ground (closed_closure _ _) ⟨hsub,hn⟩
    rw [rk_closure,rk_closure] at hs
    omega

omit [Fintype α] in
lemma entry (hX : Layout c X) (hc : Clean p X)
    (hkeep : ∀ k, k ≠ i → k ≠ s → Z k l = X k l)
    (hcov : p '' rest X l i ⊆ p '' col Z l)
    (hi : ¬ active M X l i) (hspan : M.closure (col Z l) = face M X l i) :
    Four.Entry M X Z l i s := by
  refine ⟨hkeep,?_⟩
  intro k hki hks hk
  have he := hkeep k hki hks
  let U := rest X l i \ {X k l}
  have h₁ : U ⊆ rest X l k := fun _ hx ↦ ⟨(rest_sub _ _ _) hx.1,hx.2⟩
  have h₂ : insert (X k l) U = rest X l i := by
    ext x
    by_cases hx : x = X k l
    · subst x
      simp [mem_rest hX hki]
    simp [U,hx]
  have h₃ : U ⊆ face M Z l k := by
    intro x hx
    obtain ⟨y,hy,hp⟩ := hcov ⟨x,hx.1,rfl⟩
    have hne : y ≠ Z k l := by
      intro hbad
      rw [hbad,he] at hp
      exact hx.2 (hc.injOn l (rest_sub _ _ _ hx.1) (mem_col _ _ _) hp.symm)
    exact h.closure_alias hp.symm (show y ∈ rest Z l k from ⟨hy,hne⟩)
  have hcl : M.closure (face M Z l k) = face M Z l k := M.closure_closure _
  have hko : X k l ∉ M.closure (face M Z l k) := by rw [hcl,← he]; exact hk
  have hku : X k l ∉ M.closure U := fun hm ↦ hko (M.closure_mono h₃ hm)
  constructor
  · intro hm
    have hself : Apart X X l i := fun _ _ ↦ rfl
    unfold active at hm
    rw [hself.other_face hX hX hki] at hm
    have hz := Matroid.mem_closure_insert hku hm
    rw [h₂] at hz
    exact hi hz
  · have hh := cross_inter h.ground h₃ hko
    rw [h₂,hcl] at hh
    have hsub : face M Z l k ⊆ M.closure (rest X l i) := by
      exact (M.closure_mono (rest_sub _ _ _)).trans hspan.subset
    exact (Set.subset_inter hsub Set.Subset.rfl).trans (hh.trans (M.closure_mono h₁))

lemma debt (hX : Layout c X) (hc : Clean p X) (hp : ¬ P i l)
    (ho : ∀ k, Y k l = X k l)
    (hkeep : ∀ k, k ≠ i → k ≠ s → Z k l = Y k l)
    (hcov : p '' rest Y l i ⊆ p '' col Z l) : Four.Debt M P X Y Z l i s := by
  refine ⟨?_⟩
  intro hd
  rw [same_col ho] at hd
  rw [rest,same_col ho,ho] at hcov
  obtain ⟨he,hi,hb,hs⟩ := h.drop (i := i) (X := X) hcov hd
  rw [same_col ho]
  exact ⟨he,hb,h.entry hX hc (fun k hki hks ↦ (hkeep k hki hks).trans (ho k))
    hcov hi hs,⟨hp,hi⟩,hs.subset⟩

lemma gain (hY : Layout c Y) (hZ : Layout c Z)
    (hap : Apart Y Z j i) (ha : active M Y j i)
    (hgoal : Aim M Y j T H) (ho : Z i j ∉ H) :
    Gain M Y Z j T := by
  by_cases hz : Z i j ∈ face M Y j i
  · have hm := hz
    have hsp := (hap.span_eq hY hZ hm).trans (active_closure ha).symm
    refine Gain.expose ?_ hsp ?_ (fun _ _ hn => (hap.retain hY hZ hm hn).2)
    · simpa only [rk_closure] using (congrArg (rk M) hsp).symm
    rcases hgoal with hs | ⟨k,hk,hface⟩
    · exact (ho (hs ((active_closure ha).symm ▸ hz))).elim
    refine ⟨k,hk,by_contradiction ?_⟩
    intro hn
    have hy := hface (hap.retain hY hZ hm hn).1
    exact ho hy
  · apply Gain.increase
    have hr : rk M (col Y j) = rk M (rest Y j i) :=
      (congrArg (rk M) (col_eq_insert _ _ _)).trans (rank_mem ha)
    rw [hr,col_eq_insert Z j i,hap.rest_eq hY hZ,rank_out (h.every _) hz]
    exact Nat.lt_succ_self _

lemma leaf (hX : Layout c X) (hc : Clean p X) (hfix : fixes B P X) (hs : S.ncard ≤ b/100)
    (hj : j ∈ S) (hd : ¬ M.IsBase (col X j)) (ht : ∀ k ∈ T, ¬ active M X j k)
    (hg : Aim M X j T H) (hl : thin Δ H) :
    ∃ U, Safe c P S {j} X U ∧ Clean p U ∧ Four.Win4 M X U j T := by
  rcases hg with he|⟨k,hk,hk'⟩
  · obtain ⟨U,hU,hu,hq⟩ := h.repair hX hc hfix hs hd
      ((Nat.mul_le_mul_left 4 (Set.ncard_le_ncard (Set.inter_subset_inter_right Δ he))).trans_lt hl)
    exact ⟨U,hU,hu,Or.inl hq,fun e ↦ (hq.ne e).elim⟩
  obtain ⟨i,l,hlS,hne,hp,hp',hi,ho,hf,hy⟩ := h.flex_helper hX hc hfix hs hd
    ((Nat.mul_le_mul_left 4 (Set.ncard_le_ncard (Set.inter_subset_inter_right Δ hk'))).trans_lt hl)
  let Y := turn X i j l
  have hY : Layout c Y := turn_layout hX i j l
  have hsafe : Safe c P S {j} X Y := by
    refine ⟨hY,turn_fixes (fun _ _ _ ↦ rfl) hp hp',?_⟩
    intro r hr hrj _
    exact turn_other hrj (fun e ↦ hlS (e ▸ hr))
  have hgain : Gain M X Y j T := h.gain hX hY (i := i) (fun _ hn ↦ turn_row hn) hi
    (Or.inr ⟨k,hk,Set.Subset.rfl⟩ : Aim M X j T (face M X j k))
    (by rw [show Y i j = X i l from turn_left _ _ _ _]; exact ho)
  have hscore : Pivot.score M Y + rk M (col X j) + rk M (col X l) =
      Pivot.score M X + rk M (col Y j) + rk M (col Y l) := score_turn _ _ i hne.symm
  have hpay : ∃ U, Safe c P S {j} X U ∧ Clean p U ∧ (∀ r, U r j = Y r j) ∧
      Pivot.score M X + rk M (col Y j) ≤ Pivot.score M U + rk M (col X j) := by
    rcases lt_or_ge (rk M (col Y l)) (rk M (col X l)) with hlt|hle
    · have hc' : p '' rest X l i ⊆ p '' col Y l := by
        rw [show col Y l = insert (X i j) (rest X l i) from turn_col_right hX _ _ _]
        exact Set.image_mono (Set.subset_insert _ _)
      obtain ⟨hd',ha,hb,hspan⟩ := h.drop hc' hlt
      obtain ⟨U,hU,hu,hq⟩ := h.repair hY hy (fixes_chain hfix hsafe.fixed) hs hb
        (by rw [hspan]; exact hf.resolve_left ha)
      have hv : Safe c P S {j} X U := by
        refine ⟨hU.layout,fixes_chain hsafe.fixed hU.fixed,?_⟩
        intro r hr hrj t
        have hrl : r ∉ ({l} : Set ι) := fun he ↦ hlS ((show r = l from he) ▸ hr)
        exact (hU.keep r hr hrl t).trans (hsafe.keep r hr hrj t)
      exact ⟨U,hv,hu,hU.keep j hj hne.symm,by omega⟩
    · exact ⟨Y,hsafe,hy,fun _ ↦ rfl,by omega⟩
  obtain ⟨U,hU,hu,he,hq⟩ := hpay
  refine ⟨U,hU,hu,hgain.win he hq,?_⟩
  intro _ r hr
  have hn : r ≠ i := fun e ↦ ht r hr (e.symm ▸ hi)
  exact (he r).trans (turn_row hn)

omit [Fintype α] in
lemma avoids (hY : Layout c Y) (hT : ∀ k ∈ T, Y k j = X k j)
    (hgoal : Aim M Y j T H) (ho : x ∉ H) (hnew : p x ∉ seen p X j) :
    p x ∉ seen p Y j := by
  rcases hgoal with hs|⟨k,hk,hs⟩
  · exact h.not_seen (fun he ↦ ho (hs he))
  rintro ⟨r,hr⟩
  by_cases hne : r = k
  · subst r
    change p (Y k j) = p x at hr
    rw [hT k hk] at hr
    exact hnew ⟨k,hr⟩
  exact ho (hs (h.closure_alias hr.symm (mem_rest hY hne _)))

lemma step (hX : Layout c X) (hc : Clean p X) (hY : Layout c Y) (hy : Clean p Y)
    (hp : ¬ P i j) (hp' : ¬ P i l)
    (hlj : l ≠ j) (hmj : m ≠ j) (hml : m ≠ l)
    (haj : a ≠ j) (hal : a ≠ l) (ham : a ≠ m)
    (ch : Choice p P X j i l m s a) (hnew : p (X i l) ∉ seen p X j)
    (hl : ∀ k, Y k l = X k l) (hm : ∀ k, Y k m = X k m) (ha : ∀ k, Y k a = X k a)
    (hj : Y i j = X i j) (hi : active M Y j i)
    (ht : ∀ k ∈ T, ¬ active M Y j k) (he : ∀ k ∈ T, Y k j = X k j)
    (hg : Aim M Y j T H) (ho : X i l ∉ H) :
    ∃ Z, Four.Step M c P (Clean p) X Y Z S T j i l m a s := by
  obtain ⟨Z,hZ⟩ := (ch.transport hj hl hm ha).perform hY hy hp hp' hlj hmj hml haj hal ham
  have hn : p (Y i l) ∉ seen p Y j := by rw [hl]; exact h.avoids hY he hg ho hnew
  refine ⟨Z,⟨⟨hZ.layout,hZ.fixed,fun k _ hk ↦ hZ.same k hk⟩,hZ.clean hy hn,
    h.gain hY hZ.layout hZ.apart hi hg (by rw [hZ.value,hl]; exact ho),?_,
    hZ.score_eq hlj hmj hml haj hal ham,
    h.debt hX hc hp' hl hZ.first.keep hZ.first.cover,
    h.debt hX hc ch.free hm hZ.second.keep hZ.second.cover,?_⟩⟩
  · exact fun k hk ↦ hZ.apart k (fun e ↦ ht k hk (e.symm ▸ hi))
  · rcases hZ.third with hs|⟨hq,hb⟩
    · exact ⟨fun hh ↦ (hh.ne (congrArg (rk M) (same_col hs))).elim⟩
    exact h.debt hX hc hq ha hb.keep hb.cover

end Room
end Rota.Girth.Rect
