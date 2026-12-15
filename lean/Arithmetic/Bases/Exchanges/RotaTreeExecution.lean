import Arithmetic.Bases.Exchanges.RotaTreeCalls

/-!
# Soundness of static request trees
The left subtree activates the requested row, or discharges an earlier
request. The right subtree handles an actual rank loss in the donor.
-/
noncomputable section
namespace Rota.Girth.Pivot
open Set Matroid
open scoped Classical

variable {α ι : Type*} {M : Matroid α} {c : α → ι}
    {X Y Z U V : ι → ι → α} {P : ι → ι → Prop} {n d : ℕ}
    {i j k l r : ι} {S A B T E : Set ι} {H : Set α} {z : α}

variable [Fintype α] [Fintype ι] {L : ι → Option ι → Set (ι × ι)} {o : Option ι}

lemma Boundary.branch (h : Boundary M c P X n) (hv : Offers M X P n L)
    (hreq : flag M X P n j o) (het : (i,l) ∈ L j o)
    (ha : Execute M c P X S j (some i) A) (hb : Execute M c P X S l (some i) B)
    (hla : l ∉ A) (hlb : l ∉ B) (hjb : j ∉ B) (hab : Disjoint A B) :
    Execute M c P X S j o (insert l (A ∪ B)) := by
  intro hj hsub Y T hY hx hf hd hc ht _ hg
  have hl := hv.fan.other j o hreq i l het
  obtain ⟨hp,hp',ho⟩ := hv.free j o hreq i l het
  have ha' : A ⊆ insert l (A ∪ B) := fun _ h => Or.inr (Or.inl h)
  have hb' : B ⊆ insert l (A ∪ B) := fun _ h => Or.inr (Or.inr h)
  obtain ⟨Z,hZ,hw⟩ := ha.ask hj (ha'.trans hsub) hY hx (fun b h => hf b (ha' h)) hd hc ht hp
  have hs := Set.insert_subset_insert (a:=j) ha'
  rcases hw.split with hw | ⟨hs₀,he,hi,ht'⟩
  · exact ⟨Z,hZ.weaken hs,hw⟩
  have hr := hZ.fresh_right hsub hl hla hjb hab hf
  have hl' := hr l (Or.inl rfl)
  have hfix := hb.recover (hsub (Or.inl rfl)) (hb'.trans hsub) hjb hlb
    hZ.layout (fixes_chain hx hZ.fixed) (fun b h => hr b (Or.inr h)) hl' hp hp'
  have hle : j ∉ insert l B := fun h => h.elim hl.symm hjb
  have ho' : Z i l ∉ screen M X j o := by rw [hl']; exact ho
  obtain ⟨U,hU,hwin⟩ := h.spend hZ.layout hj hle hl hp hp' hi (hg.prefix he ht') ho' hfix
  have hle' : insert j (insert l (insert l B)) ⊆ insert j (insert l (A ∪ B)) := by
    rw [Set.insert_idem]
    exact Set.insert_subset_insert (Set.insert_subset_insert Set.subset_union_right)
  exact ⟨U,hZ.then_do hU hs hle',hwin.prefix hs₀ he ht'⟩

theorem Boundary.execute (h : Boundary M c P X n) (hv : Offers M X P n L)
    (hS : S.ncard ≤ n/100) (p : Plan (flag M X P n) L j o E) :
    Execute M c P X S j o E := by
  induction p with
  | leaf hf =>
    intro hj _ Y T hY hx _ hd _ ht hr hg
    have hsp : Sparse n _ := by_contradiction fun hn => hf ⟨hr,hn⟩
    simpa using h.leaf hY hx hS hj hd ht hg hsp
  | branch hf he _ _ hla _ hlb hjb hab hA hB =>
    exact h.branch hv hf he hA hB hla hlb hjb hab

theorem Boundary.finish (alloc : Allocation ι) (h : Boundary M c P X n)
    (hv : Offers M X P n L) (hi : Fintype.card ι = n) (hn : 100000 ≤ n)
    (hX : Best M c X P X) : Solved M c := by
  refine ⟨X,hX.layout,fun j => ?_⟩
  by_contra hd
  obtain ⟨E,p,_,hsize⟩ := alloc n (flag M X P n) L hi hn hv.fan j none
  let S := insert j E
  have hS : S.ncard ≤ n/100 := by
    unfold S
    have := Set.ncard_insert_le j E
    omega
  have hc : Anchor M X X j := fun _ h => ⟨h,Set.Subset.rfl⟩
  obtain ⟨Y,hY,hw⟩ := h.execute hv hS p (Or.inl rfl) (Set.subset_insert _ _) X ∅ hX.layout
    hX.fixed (fun _ _ _ => rfl) hd hc (fun _ h => h.elim) hd (Or.inl Set.Subset.rfl)
  exact hw.empty.not_ge (hX.max Y hY.layout hY.fixed)

end Rota.Girth.Pivot
