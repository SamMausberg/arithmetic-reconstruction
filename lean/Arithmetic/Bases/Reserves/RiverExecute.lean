import Arithmetic.Bases.Reserves.RiverPlan
import Arithmetic.Bases.Reserves.RiverRepair

/-!
# Executing the shorter lists

The two subcalls use the original execution invariant. Only the size of
a protected set and the sparsity thresholds have changed.
-/
noncomputable section
namespace Rota.Girth.River
open Set Matroid Pivot
open scoped Classical

variable {α ι : Type*} {M : Matroid α} {c : α → ι}
    {X Y Z U V : ι → ι → α} {P : ι → ι → Prop} {n d : ℕ}
    {i j k l r : ι} {S A B T E : Set ι} {H : Set α} {z : α}

structure Choices (M : Matroid α) (X : ι → ι → α) (P : ι → ι → Prop)
    (n : ℕ) (L : ι → Option ι → Set (ι × ι)) : Prop where
  fan : Lists n (demand M X P n) L
  free : ∀ j o, demand M X P n j o → ∀ i l, (i,l) ∈ L j o →
    ¬ P i j ∧ ¬ P i l ∧ X i l ∉ screen M X j o

variable [Fintype α] [Fintype ι] {L : ι → Option ι → Set (ι × ι)} {o : Option ι}

lemma Broad.repair (h : Broad M P n d) (hY : Layout c Y) (_hx : fixes X P Y)
    (hS : S.ncard ≤ n/6) (hd : ¬ M.IsBase (col Y j))
    (hsp : Thin n (M.closure (col Y j))) :
    ∃ U, Safe c P S {j} Y U ∧ score M Y < score M U := by
  obtain ⟨U,hU,hf,hq,hk⟩ := h.repair_many hY hS hd hsp
  exact ⟨U,⟨hU,hf,hk⟩,hq⟩

lemma Broad.leaf (h : Broad M P n d) (hY : Layout c Y) (hx : fixes X P Y)
    (hS : S.ncard ≤ n/6) (hj : j ∈ S) (hd : ¬ M.IsBase (col Y j))
    (ha : ∀ k ∈ T, ¬ active M Y j k) (hg : Aim M Y j T H) (hsp : Thin n H) :
    ∃ U, Safe c P S {j} Y U ∧ Win M Y U j T := by
  rcases hg with he|⟨k,hk,hk'⟩
  · obtain ⟨U,hU,hq⟩ := h.repair hY hx hS hd
      ((Nat.mul_le_mul_left 5 (Set.ncard_le_ncard he)).trans_lt hsp)
    exact ⟨U,hU,Or.inl hq⟩
  obtain ⟨i,l,hlS,hl,hp,hp',hi,ho,hf⟩ := h.flex_helper h.labels hY hS hd (ha k hk)
    ((Nat.mul_le_mul_left 5 (Set.ncard_le_ncard hk')).trans_lt hsp)
  have hgoal : Aim M Y j T (face M Y j k) := Or.inr ⟨k,hk,Set.Subset.rfl⟩
  have hfix : Loss M Y (turn Y i j l) l i →
      ∃ U, Safe c P S {l} (turn Y i j l) U ∧ score M (turn Y i j l) < score M U := by
    intro hloss
    apply h.repair (turn_layout hY i j l) (turn_fixes hx hp hp') hS hloss.defect
    rw [hloss.span]
    exact thin_of_sparse (hf.resolve_left hloss.essential)
  obtain ⟨U,hU,hwin⟩ := (h.boundary c X).spend hY hj (show j ∉ ({l} : Set ι) from hl.symm)
    hl hp hp' hi hgoal ho hfix
  refine ⟨U,⟨hU.layout,hU.fixed,?_⟩,hwin⟩
  intro r hr hrj
  apply hU.keep r hr
  have hrl : r ≠ l := fun e => hlS (e ▸ hr)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨hrj,hrl,hrl⟩

lemma Broad.branch (h : Broad M P n d) (hv : Choices M X P n L)
    (hreq : demand M X P n j o) (het : (i,l) ∈ L j o)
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
  obtain ⟨U,hU,hwin⟩ := (h.boundary c X).spend hZ.layout hj hle hl hp hp' hi (hg.prefix he ht') ho' hfix
  have hle' : insert j (insert l (insert l B)) ⊆ insert j (insert l (A ∪ B)) := by
    rw [Set.insert_idem]
    exact Set.insert_subset_insert (Set.insert_subset_insert Set.subset_union_right)
  exact ⟨U,hZ.then_do hU hs hle',hwin.prefix hs₀ he ht'⟩

theorem Broad.execute (h : Broad M P n d) (hv : Choices M X P n L)
    (hS : S.ncard ≤ n/6) (p : Plan (demand M X P n) L j o E) :
    Execute M c P X S j o E := by
  induction p with
  | leaf hf =>
    intro hj _ Y T hY hx _ hd _ ht hr hg
    have hsp : Thin n _ := by_contradiction fun hn => hf ⟨hr,hn⟩
    simpa using h.leaf hY hx hS hj hd ht hg hsp
  | branch hf he _ _ hla _ hlb hjb hab hA hB =>
    exact h.branch hv hf he hA hB hla hlb hjb hab


theorem Broad.finish (h : Broad M P n d) (hv : Choices M X P n L)
    (hX : Best M c X P X) : Solved M c := by
  refine ⟨X,hX.layout,fun j => ?_⟩
  by_contra hd
  obtain ⟨E,p,_,hsize⟩ := hv.fan.plan h.rows h.large j none
  let S := insert j E
  have hS : S.ncard ≤ n/6 := by
    unfold S
    have := Set.ncard_insert_le j E
    have := h.large
    omega
  have hc : Anchor M X X j := fun _ h => ⟨h,Set.Subset.rfl⟩
  obtain ⟨Y,hY,hw⟩ := h.execute hv hS p (Or.inl rfl) (Set.subset_insert _ _) X ∅ hX.layout
    hX.fixed (fun _ _ _ => rfl) hd hc (fun _ h => h.elim) hd (Or.inl Set.Subset.rfl)
  exact hw.empty.not_ge (hX.max Y hY.layout hY.fixed)

end Rota.Girth.River
