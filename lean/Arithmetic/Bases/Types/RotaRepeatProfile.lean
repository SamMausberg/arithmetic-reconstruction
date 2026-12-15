import Arithmetic.Bases.Types.RotaRepeatRank

/-!
# Regular incidence and nested subprofiles

Split each slot into equal blocks on one side of an incidence graph.
The regular bipartite edge colouring gives both the prescribed subprofiles
and the eventual assignment to copies of each row.
-/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Repeat
open Binary

variable {α ι κ : Type*} [DecidableEq α] [Fintype ι] [Fintype κ]
    {R : Rank α} {A B C D X Y : Finset α} {P Q : ι → Finset α}
    {n m a b c d u v s t l : ℕ}

abbrev Edge (P : ι → Finset α) := Σ i, ↥(P i)
def pt (e : Edge P) : α := e.2.val

structure Split (A : Finset α) (P : ι → Finset α) (g t : ℕ) where
  block : Edge P → Fin g
  color : Edge P → Fin t
  unique : ∀ e e', e.fst = e'.fst → block e = block e' → color e = color e' → e = e'
  at_slot : ∀ i k w, ∃ e, e.fst = i ∧ block e = k ∧ color e = w
  proper : ∀ e e', pt e = pt e' → color e = color e' → e = e'
  at_point : ∀ x ∈ A, ∀ w, ∃ e, pt e = x ∧ color e = w

lemma freq_card (P : ι → Finset α) (x : α) :
    freq P x = {i : ι | x ∈ P i}.ncard := by
  have he : {i : ι | x ∈ P i} = ↑(univ.filter fun i ↦ x ∈ P i) := by ext; simp
  rw [freq,he,Set.ncard_coe_finset,sum_boole,Nat.cast_id]

lemma Profile.split (h : Profile A P t (s*t)) : Nonempty (Split A P s t) := by
  let l : Edge P → ι := Sigma.fst
  let r : Edge P → ↥A := fun e ↦ ⟨pt e, h.sub _ e.2.property⟩
  have hl (i : ι) : {e | l e = i}.ncard = s*t := by
    rw [show {e | l e = i} = {e : Σ j, ↥(P j) | e.fst = i} from rfl, Regular.sigma_card]
    simpa [Nat.card_eq_fintype_card] using h.size i
  have hr (x : ↥A) : {e | r e = x}.ncard = t := by
    rw [← h.count x x.property,freq_card]
    refine Set.ncard_congr (fun e _ ↦ e.fst) ?_ ?_ ?_
    · intro e he
      have he' : pt e = x.val := congrArg Subtype.val (show r e = x from he)
      exact he' ▸ (show pt e ∈ P e.fst from e.2.property)
    · rintro ⟨i,y⟩ ⟨j,z⟩ hy hz h'
      change i = j at h'
      subst j
      have hh := (show r ⟨i,y⟩ = x from hy).trans (show r ⟨i,z⟩ = x from hz).symm
      have he : y = z := Subtype.ext (congrArg (fun x : ↥A ↦ x.val) hh)
      rw [he]
    · intro i hi
      exact ⟨⟨i,x.val,hi⟩,rfl,rfl⟩
  obtain ⟨d,hd,hd'⟩ := Regular.split l (fun _ ↦ s) t hl
  obtain ⟨f,hf,hf'⟩ := Regular.edge_color hd' hr
  refine ⟨⟨fun e ↦ (d e).snd, f, ?_, ?_, ?_, ?_⟩⟩
  · intro e e' hfst hblk hc
    have he : d e = d e' :=
      Sigma.ext ((hd e).trans (hfst.trans (hd e').symm)) (heq_of_eq hblk)
    exact (hf (d e')).injOn he rfl hc
  · intro i k w
    obtain ⟨e,he,hc⟩ := (hf ⟨i,k⟩).surjOn (a := w) trivial
    change d e = ⟨i,k⟩ at he
    refine ⟨e,(hd e).symm.trans (congrArg Sigma.fst he),?_,hc⟩
    exact congrArg (fun z : Σ _ : ι, Fin s ↦ z.snd) he
  · intro e e' he hc
    have he' : r e = r e' := Subtype.ext he
    exact (hf' (r e')).injOn he' rfl hc
  · intro x hx w
    obtain ⟨e,he,hc⟩ := (hf' ⟨x,hx⟩).surjOn (a := w) trivial
    exact ⟨e,congrArg Subtype.val (show r e = ⟨x,hx⟩ from he),hc⟩

lemma Profile.extract (h : Profile A P t (s*t)) (hu : u ≤ t) :
    ∃ Q, Profile A Q u (s*u) ∧ ∀ i, Q i ⊆ P i := by
  obtain ⟨e⟩ := h.split
  let Q (i : ι) := (P i).filter (fun x ↦ ∃ hx : x ∈ P i, (e.color ⟨i,x,hx⟩).val < u)
  have hq (i : ι) : Q i ⊆ P i := filter_subset _ _
  let c (i : ι) (x : α) (hx : x ∈ Q i) : Edge P := ⟨i,x,hq i hx⟩
  have hc (i : ι) (x : α) (hx : x ∈ Q i) : (e.color (c i x hx)).val < u :=
    (mem_filter.mp hx).2.elim fun _ h' ↦ h'
  let k (i : ι) (x : α) (hx : x ∈ Q i) : Fin u := ⟨_, hc i x hx⟩
  have hk (i i' : ι) (x x' : α) (hx : x ∈ Q i) (hx' : x' ∈ Q i')
      (he : k i x hx = k i' x' hx') :
      e.color (c i x hx) = e.color (c i' x' hx') :=
    Fin.ext (congrArg (@Fin.val u) he)
  refine ⟨Q,⟨fun i ↦ (hq i).trans (h.sub i),?_,?_⟩,hq⟩
  · intro i
    have he : s*u = (Set.univ : Set (Fin s × Fin u)).ncard := by
      simp [Set.ncard_univ,Nat.card_eq_fintype_card]
    rw [← Set.ncard_coe_finset,he]
    refine Set.ncard_congr (fun x hx ↦ (e.block (c i x hx), k i x hx)) (fun _ _ ↦ trivial) ?_ ?_
    · intro x y hx hy he
      exact congrArg pt (e.unique (c i x hx) (c i y hy) rfl (Prod.mk.inj he).1 (hk _ _ _ _ hx hy (Prod.mk.inj he).2))
    · rintro ⟨b,w⟩ -
      obtain ⟨⟨j,x,hx⟩,hj,hb,hw⟩ := e.at_slot i b (Fin.castLE hu w)
      change j = i at hj
      subst j
      have hq' : x ∈ Q i :=
        mem_filter.mpr ⟨hx,hx,by rw [hw]; exact w.isLt⟩
      exact ⟨x,hq',Prod.ext hb (Fin.ext (congrArg (@Fin.val t) hw))⟩
  · intro x hx
    have he : u = (Set.univ : Set (Fin u)).ncard := by simp [Set.ncard_univ]
    rw [freq_card,he]
    refine Set.ncard_congr (fun i hi ↦ k i x hi) (fun _ _ ↦ trivial) ?_ ?_
    · intro i j hi hj he
      exact congrArg Sigma.fst (e.proper (c i x hi) (c j x hj) rfl (hk _ _ _ _ hi hj he))
    · intro w _
      obtain ⟨⟨i,y,hy⟩,he,hw⟩ := e.at_point x hx (Fin.castLE hu w)
      change y = x at he
      subst y
      have hq' : x ∈ Q i :=
        mem_filter.mpr ⟨hy,hy,by rw [hw]; exact w.isLt⟩
      exact ⟨i,hq',Fin.ext (congrArg (@Fin.val t) hw)⟩

lemma regular_profile (ι : Type*) [Fintype ι] (hA : A.card = s * Fintype.card ι)
    (hu : u ≤ Fintype.card ι) :
    ∃ P : ι → Finset α, Profile A P u (s*u) := by
  have h : Profile A (fun _ : ι ↦ A) (Fintype.card ι) (s * Fintype.card ι) :=
    ⟨fun _ ↦ Subset.rfl,fun _ ↦ hA,fun x hx ↦ by simp [freq,hx]⟩
  obtain ⟨P,hp,_⟩ := h.extract hu
  exact ⟨P,hp⟩

end Rota.Repeat
