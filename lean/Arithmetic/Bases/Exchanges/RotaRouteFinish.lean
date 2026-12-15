import Arithmetic.Bases.Exchanges.RotaRouteCover

/-!
# Soundness of a routed request plan
-/
noncomputable section
namespace Rota.Girth.Four
open Set Matroid Pivot
open scoped Classical

variable {α ι : Type*} {M : Matroid α} {c : α → ι}
    {X Y Z U V : ι → ι → α} {P : ι → ι → Prop} {n d : ℕ}
    {i j k l m m' r s t : ι} {S A B C D T E : Set ι} {H : Set α} {o : Option ι}
    {L : ι → Option ι → Set (ι × ι)} {R : Routes ι} {Good : (ι → ι → α) → Prop}

variable [Fintype ι]

lemma Support.branch (h : Support M c P Good X n L R)
    (hr : Four.mark M X P n j o) (he : (i,l) ∈ L j o) (hir : i ≠ r) (hit : i ≠ t)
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
  have z := Zones.mk' hsub (h.fan.other j o hr i l he)
    (h.fan.third j o hr i l he m hm) (h.fan.fourth j o hr i l he m hm m' hm')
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

theorem Support.execute (h : Support M c P Good X n L R)
    (hS : S.ncard ≤ n/100) (p : Plan (Four.mark M X P n) L R j o r t E) :
    Execute M c P Good X S j o r t E := by
  induction p with
  | leaf hf =>
    intro hj _ Y T hY hy hx _ hd _ ht _ hr hg
    have hsp : thin n _ := by_contradiction fun hn => hf ⟨hr,hn⟩
    simpa using h.leaf hY hy hx hS hj hd ht hg hsp
  | branch hr he hir hit hm hm' _ _ _ _ hs hab hac had hbc hbd hcd hA hB hC hD =>
    exact h.branch hr he hir hit hm hm' hA hB hC hD hs hab hac had hbc hbd hcd

theorem Support.finish (alloc : Allocation ι) (h : Support M c P Good X n L R)
    (hi : Fintype.card ι = n) (hn : 100000000 ≤ n) (hX : Layout c X) (hg : Good X)
    (hmax : ∀ Y, Layout c Y → Good Y → fixes X P Y → score M Y ≤ score M X) : Solved M c := by
  refine ⟨X,hX,fun j => ?_⟩
  by_contra hd
  obtain ⟨E,p,_,hsize⟩ := alloc n (Four.mark M X P n) L R hi hn h.fan j none j j
  let S := insert j E
  have hS : S.ncard ≤ n/100 := by
    unfold S
    have := Set.ncard_insert_le j E
    omega
  have hc : Entry M X X j j j := ⟨fun _ _ _ => rfl,fun _ _ _ a => ⟨a,Set.Subset.rfl⟩⟩
  obtain ⟨Y,hY,hy,hw⟩ := h.execute hS p (Or.inl rfl) (Set.subset_insert _ _) X ∅ hX hg
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) hd hc (by simp) (by simp) hd (Or.inl Set.Subset.rfl)
  exact hw.1.empty.not_ge (hmax Y hY.layout hy hY.fixed)

end Rota.Girth.Four
