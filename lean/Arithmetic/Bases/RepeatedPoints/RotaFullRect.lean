import Arithmetic.Bases.RepeatedPoints.RotaFullRectSupport
import Arithmetic.Bases.RepeatedPoints.RotaFullRectClean
import Arithmetic.Bases.Exchanges.RotaRouteCover

/-! Executing a four-child plan in a rectangular block. -/
noncomputable section
namespace Rota.Girth.Rect
open Set Matroid Pivot Four Route
open scoped Classical

section

variable {α ι : Type*} {M : Matroid α} {c : α → ι}
    {X Y Z U V : ι → ι → α} {P : ι → ι → Prop} {b : ℕ} {Δ : Set α} {W : Set ι}
    {i j k l m m' r s t : ι} {S A B C D T E : Set ι} {H : Set α} {o : Option ι}
    {L : ι → Option ι → Set (ι × ι)} {R : Routes ι} {Good : (ι → ι → α) → Prop}

variable [Fintype ι]

lemma Prepared.branch (h : Prepared M c P Good X Δ W b L R)
    (hr : marked M X P Δ j o) (he : (i,l) ∈ L j o) (hir : i ≠ r) (hit : i ≠ t)
    (hm : m ∈ R.more j i l) (hm' : m' ∈ R.last j i l m)
    (hA : Execute M c P Good X S j (some i) r t A)
    (hB : Execute M c P Good X S l (some i) i (R.aux j i l m) B)
    (hC : Execute M c P Good X S m (some i) i i C)
    (hD : Execute M c P Good X S m' (some (R.aux j i l m)) (R.aux j i l m) (R.aux j i l m) D)
    (hs : Disjoint ({j,l,m,m'} : Set ι) (A ∪ B ∪ C ∪ D))
    (hab : Disjoint A B) (hac : Disjoint A C) (had : Disjoint A D)
    (hbc : Disjoint B C) (hbd : Disjoint B D) (hcd : Disjoint C D) :
    Execute M c P Good X S j o r t (whole l m m' A B C D) := by
  intro hj hsub Y T hY hy hx hf hd hc ht hv _ hg
  have z := Zones.mk' hsub (h.localFan.fan.other j o hr i l he)
    (h.localFan.fan.third j o hr i l he m hm) (h.localFan.fan.fourth j o hr i l he m hm m' hm')
    hs hab hac had hbc hbd hcd
  obtain ⟨Z,hZ,hz,hw⟩ := hA.ask hj (Zones.source.trans hsub) hir hit hY hy hx
    (fun _ ha => hf _ (Zones.source ha)) hd hc ht hv (h.free hr he)
  rcases hw.split with hwin | ⟨hscore,hsp,hi,ht'⟩
  · exact ⟨Z,hZ.weaken Zones.left_sub,hz,hwin⟩
  have hq := z.fresh hZ hf
  have heq := hw.2 hscore
  have hxi := (heq i (Or.inl rfl)).trans (hc.same i hir hit)
  have hval : ∀ k ∈ T, Z k j = Y k j := fun k hk => heq k (Or.inr hk)
  have hfix := fixes_chain hx hZ.fixed
  obtain ⟨U,hU⟩ := h.spend (S:=S) hr he hm hm' hZ.layout hz hfix
    (hq l (Or.inl (Or.inl (Or.inl rfl)))) (hq m (Or.inl (Or.inr (Or.inl rfl))))
    (hq m' (Or.inr (Or.inl rfl))) hxi hi
    (fun k hk => (ht' k hk).1) (fun k hk => (hval k hk).trans (hv k hk))
    (hg.prefix hsp ht')
  obtain ⟨V,hV,hv',hw'⟩ := hU.cover hB hC hD z hq hj hfix
  exact ⟨V,hZ.then_do hV Zones.left_sub Set.Subset.rfl,hv',hw'.prefix hscore hsp ht' hval⟩

theorem Prepared.execute (h : Prepared M c P Good X Δ W b L R)
    (hS : S.ncard ≤ b/100) (p : Four.Plan (marked M X P Δ) L R j o r t E) :
    Execute M c P Good X S j o r t E := by
  induction p with
  | leaf hf =>
    intro hj _ Y T hY hy hx _ hd _ ht _ hr hg
    have hsp : Rect.thin Δ _ := by_contradiction fun hn => hf ⟨hr,hn⟩
    simpa using h.leaf hY hy hx hS hj hd ht hg hsp
  | branch hr he hir hit hm hm' _ _ _ _ hs hab hac had hbc hbd hcd hA hB hC hD =>
    exact h.branch hr he hir hit hm hm' hA hB hC hD hs hab hac had hbc hbd hcd

theorem Prepared.finish (h : Prepared M c P Good X Δ W b L R)
    (hw : W.ncard = b) (hb : 100000000 ≤ b) (hX : Layout c X) (hg : Good X)
    (hmax : ∀ Y, Layout c Y → Good Y → fixes X P Y → Pivot.score M Y ≤ Pivot.score M X)
    (hj : j ∈ W) : M.IsBase (col X j) := by
  by_contra hd
  obtain ⟨E,p,hsize⟩ := h.localFan.plan hw hb hj
  let S := insert j E
  have hS : S.ncard ≤ b/100 := by
    unfold S
    have := Set.ncard_insert_le j E
    omega
  have hc : Entry M X X j j j := ⟨fun _ _ _ => rfl,fun _ _ _ a => ⟨a,Set.Subset.rfl⟩⟩
  obtain ⟨Y,hY,hy,hw⟩ := h.execute hS p (Or.inl rfl) (Set.subset_insert _ _) X ∅ hX hg
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) hd hc (by simp) (by simp) hd (Or.inl Set.Subset.rfl)
  exact hw.1.empty.not_ge (hmax Y hY.layout hy hY.fixed)

end

variable {α β ι : Type*} {M : Matroid α} {c : α → ι} {p : α → β}
    {X Y Z U V B : ι → ι → α} {P Q : ι → ι → Prop} {n d b : ℕ}
    {i j k l m a r s t : ι} {S T E A C : Set ι} {H Δ : Set α} {x y z : α}
    {o : Option ι}

variable [Fintype α] [Fintype ι]

theorem Room.solve (h : Room M c p P B Δ A C n d b) :
    ∃ X, Layout c X ∧ fixes B P X ∧ ∀ j, M.IsBase (col X j) := by
  obtain ⟨Y,hY,hy,hf⟩ := h.exists_clean
  obtain ⟨X,hX⟩ := optimum M P hY hy
  have hg := fixes_chain hf hX.fixed
  obtain ⟨L,R,hs⟩ := h.support hX.layout hg hX.clean
  refine ⟨X,hX.layout,hg,fun j ↦ ?_⟩
  by_contra hd
  exact hd (hs.finish h.cols h.large hX.layout hX.clean
    (fun Z hZ hz hf ↦ hX.max Z hZ hz (fixes_chain hX.fixed hf)) (h.interior hg hd))

end Rota.Girth.Rect
