import Arithmetic.Bases.Prefix.DeltaComponents
import Arithmetic.Bases.Arrays.RotaRegularColor

/-! Orient a two-regular multigraph by edge-colouring its incidence graph.
    The column and vertex sets need not be identified in advance. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α ι : Type*} [Finite α] [Finite ι] {B : Set α} {D : ι → Set α}

omit [Finite ι] [Finite α] in
lemma ncard_of_bijOn {f : ι → α} {U : Set ι} (h : BijOn f U B) :
    U.ncard = B.ncard := by
  rw [← h.image_eq,ncard_image_of_injOn h.injOn]

/-- A set of two omissions per column and two appearances per vertex can
    be indexed as consecutive pairs in a fixed-point-free permutation. -/
theorem orient_omissions [Nonempty ι] (hs : ∀ i, D i ⊆ B)
    (hd : ∀ i, (D i).ncard = 2) (hv : ∀ b ∈ B, {i | b ∈ D i}.ncard = 2) :
    ∃ (t : ι → α) (σ : α → α), BijOn t univ B ∧ BijOn σ B B ∧
      (∀ b ∈ B, σ b ≠ b) ∧ ∀ i, D i = {t i,σ (t i)} := by
  let E := {p : ι × α // p.2 ∈ D p.1}
  let l (e : E) := e.val.1
  let r (e : E) : B := ⟨e.val.2,hs _ e.property⟩
  have hl (i : ι) : {e | l e = i}.ncard = 2 := by
    rw [← hd i]
    apply ncard_of_bijOn (f := fun e : E ↦ e.val.2)
    refine ⟨?_,?_,?_⟩
    · rintro ⟨⟨j,a⟩,ha⟩ he
      change j = i at he
      exact he ▸ ha
    · intro e he f hf hh
      exact Subtype.ext (Prod.ext ((show l e = i from he).trans (show l f = i from hf).symm) hh)
    · intro a ha
      exact ⟨⟨(i,a),ha⟩,rfl,rfl⟩
  have hr (b : B) : {e | r e = b}.ncard = 2 := by
    rw [← hv b.val b.property]
    apply ncard_of_bijOn (f := l)
    refine ⟨?_,?_,?_⟩
    · intro e he
      have hh : e.val.2 = b.val := congrArg Subtype.val (show r e = b from he)
      exact hh ▸ e.property
    · intro e he f hf hh
      have hr' : r e = r f := (show r e = b from he).trans (show r f = b from hf).symm
      exact Subtype.ext (Prod.ext hh (congrArg Subtype.val hr'))
    · intro i hi
      exact ⟨⟨(i,b.val),hi⟩,rfl,rfl⟩
  obtain ⟨col,hL,hR⟩ := Rota.Regular.edge_color hl hr
  have hh (c : Fin 2) (i : ι) : ∃ e, l e = i ∧ col e = c :=
    (hL i).surjOn (mem_univ c)
  choose u hu hc using hh
  let f (c : Fin 2) (i : ι) := (r (u c i)).val
  have hf (c : Fin 2) : BijOn (f c) univ B := by
    refine ⟨fun _ _ ↦ (r _).property,?_,?_⟩
    · intro i _ j _ he
      have hr' : r (u c i) = r (u c j) := Subtype.ext he
      have he' := (hR _).injOn (show r (u c i) = r (u c i) from rfl)
        hr'.symm ((hc c i).trans (hc c j).symm)
      exact (hu c i).symm.trans ((congrArg l he').trans (hu c j))
    · intro a ha
      obtain ⟨e,he,hcol⟩ := (hR ⟨a,ha⟩).surjOn (mem_univ c)
      have he' := (hL (l e)).injOn (show l (u c (l e)) = _ from hu _ _)
        (show l e = l e from rfl) ((hc _ _).trans hcol.symm)
      exact ⟨l e,mem_univ _,congrArg Subtype.val
        ((congrArg r he').trans (show r e = ⟨a,ha⟩ from he))⟩
  have hm (c : Fin 2) (i : ι) : f c i ∈ D i := by
    have hh : f c i ∈ D (l (u c i)) := (u c i).property
    rwa [hu] at hh
  have hne (i : ι) : f 0 i ≠ f 1 i := by
    intro he
    have hr : r (u 0 i) = r (u 1 i) := Subtype.ext he
    have hh : u 0 i = u 1 i := Subtype.ext
      (Prod.ext ((hu _ _).trans (hu _ _).symm) (congrArg Subtype.val hr))
    have h01 : (0 : Fin 2) = 1 :=
      (hc 0 i).symm.trans ((congrArg col hh).trans (hc 1 i))
    contradiction
  let σ := f 1 ∘ invFunOn (f 0) univ
  have hinv := (hf 0).invOn_invFunOn
  have he (i : ι) : σ (f 0 i) = f 1 i := congrArg (f 1) (hinv.1 (mem_univ i))
  refine ⟨f 0,σ,hf 0,(hf 1).comp (BijOn.symm hinv.symm (hf 0)),?_,?_⟩
  · intro b hb
    obtain ⟨i,_,rfl⟩ := (hf 0).surjOn hb
    rw [he]
    exact (hne _).symm
  · intro i
    rw [he]
    exact (eq_of_subset_of_ncard_le (pair_subset_iff.mpr ⟨hm 0 i,hm 1 i⟩)
      (by rw [hd,ncard_pair (hne i)])).symm

end Rota.Delta
