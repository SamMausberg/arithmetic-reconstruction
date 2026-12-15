import Arithmetic.Bases.Exceptional.RotaSumOmissions
import Arithmetic.Bases.Prefix.DeltaOrient

/-! Equivalence between regular omission witnesses and full layouts. -/
noncomputable section
open Set Function
namespace Rota.Delta
variable {α : Type*} [Finite α] {C : Type} [Finite C] {k m n t : ℕ}
  {R : Rank α} {B : Set α} {X : Fin k → Set α}

omit [Finite α] in
lemma range_size {I : Type*} [Finite I] (f : I → α) : (range f).ncard ≤ Nat.card I := by
  rw [← Nat.card_coe_set_eq]
  exact Finite.card_range_le f

omit [Finite α] in
lemma injective_by_size {I : Type*} [Finite I] {f : I → α}
    (h : (range f).ncard = Nat.card I) : Injective f := by
  have he : (f '' univ).ncard = (univ : Set I).ncard := by rw [image_univ,h,ncard_univ]
  exact fun _ _ hg => (injOn_of_ncard_image_eq he) (mem_univ _) (mem_univ _) hg

theorem CanFill.of_rows (hb : R.Base B) (hn : R univ = n) (ht : t+k = n)
    (z : Fin t → Fin n → α) (x : Fin k → Fin n → α)
    (hz : ∀ a, range (z a) = B) (hx : ∀ a, range (x a) = X a)
    (hc : ∀ i, R (range (fun a => z a i) ∪ range (fun a => x a i)) = n) :
    CanFill R B X n := by
  let U (i : Fin n) := range fun a => z a i
  have hb' := (R.base_ncard hb).trans hn
  have hs (i) : U i ⊆ B := by
    rintro _ ⟨a,rfl⟩
    rw [← hz a]
    exact ⟨i,rfl⟩
  have hu (i) : (U i).ncard = t := by
    have h₁ : (U i).ncard ≤ t := (range_size _).trans_eq (Nat.card_fin t)
    have h₂ := (range_size (fun a => x a i)).trans_eq (Nat.card_fin k)
    have hr := (R.union_le (U i) (range (fun a => x a i))).trans
      (Nat.add_le_add (R.cap _) (R.cap _))
    change R (U i ∪ range (fun a => x a i)) ≤ _ at hr
    have h₃ : R (U i ∪ range (fun a => x a i)) = n := hc i
    omega
  have hi (a) : Injective (z a) := injective_by_size (by rw [hz,hb',Nat.card_fin])
  have hj (i) : Injective (fun a => z a i) := injective_by_size ((hu i).trans (Nat.card_fin _).symm)
  refine ⟨Fin n,inferInstance,Nat.card_fin n,
    ⟨⟨x, (fun i => B \ U i),hx,fun _ => diff_subset,?_,?_,?_⟩⟩⟩
  · intro i
    change (B \ U i).ncard = k
    have hh := ncard_diff_add_ncard_of_subset (hs i)
    rw [hu,hb'] at hh
    omega
  · intro b hm
    choose f hf using fun a => (show b ∈ range (z a) by rw [hz]; exact hm)
    have hfi : Injective f := by
      intro a a' he
      apply hj (f a')
      exact (show z a (f a') = b by rw [← he,hf]).trans (hf a').symm
    have he : {i | b ∈ B \ U i} = (range f)ᶜ := by
      ext i
      simp only [mem_setOf_eq,mem_diff,hm,true_and,mem_compl_iff]
      apply not_congr
      constructor
      · rintro ⟨a,ha⟩
        exact ⟨a,hi a ((hf a).trans ha.symm)⟩
      rintro ⟨a,rfl⟩
      exact ⟨a,hf a⟩
    have hm' := ncard_add_ncard_compl (range f)
    rw [ncard_range_of_injective hfi,Nat.card_fin,Nat.card_fin] at hm'
    rw [he]
    omega
  intro i
  rw [diff_diff_cancel_left (hs i),hn]
  exact hc i


theorem distribute {ι : Type*} [Finite ι] {D : ι → Set α}
    (hs : ∀ i, D i ⊆ B) (hd : ∀ i, (D i).ncard = t)
    (hv : ∀ b ∈ B, {i | b ∈ D i}.ncard = t) :
    ∃ z : Fin t → ι → α, (∀ a, range (z a) = B) ∧
      ∀ i, range (fun a => z a i) = D i := by
  let E := {p : ι × α // p.2 ∈ D p.1}
  let l (e : E) := e.val.1
  let r (e : E) : B := ⟨e.val.2,hs _ e.property⟩
  have hl (i : ι) : {e | l e = i}.ncard = t := by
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
  have hr (b : B) : {e | r e = b}.ncard = t := by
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
  have hh (c : Fin t) (i : ι) : ∃ e, l e = i ∧ col e = c :=
    (hL i).surjOn (mem_univ c)
  choose u hu hc using hh
  let f (c : Fin t) (i : ι) := (r (u c i)).val
  have hf (c : Fin t) : BijOn (f c) univ B := by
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
  have hm (c : Fin t) (i : ι) : f c i ∈ D i := by
    have hh : f c i ∈ D (l (u c i)) := (u c i).property
    rwa [hu] at hh
  refine ⟨f,fun c => by simpa only [image_univ] using (hf c).image_eq,fun i => ?_⟩
  have hi : Injective (fun a => f a i) := by
    intro a b he
    have hr : r (u a i) = r (u b i) := Subtype.ext he
    have hh : u a i = u b i := Subtype.ext
      (Prod.ext ((hu _ _).trans (hu _ _).symm) (congrArg Subtype.val hr))
    exact (hc a i).symm.trans ((congrArg col hh).trans (hc b i))
  apply eq_of_subset_of_ncard_le (range_subset_iff.mpr (fun c => hm c i))
  rw [ncard_range_of_injective hi,Nat.card_fin,hd]

theorem Omissions.realize (p : Omissions R B X C) (hb : R.Base B)
    (ht : t+k = R univ) (hc : Nat.card C = R univ) :
    ∃ z : Fin t → C → α, (∀ a, range (z a) = B) ∧
      ∀ i, R (range (fun a => z a i) ∪ range (fun a => p.extra a i)) = R univ := by
  have hs (i) : (B \ p.gap i).ncard = t := by
    have hh := ncard_diff_add_ncard_of_subset (p.sub i)
    rw [p.size,R.base_ncard hb] at hh
    omega
  have hd (b) (h : b ∈ B) : {i | b ∈ B \ p.gap i}.ncard = t := by
    have he : {i | b ∈ B \ p.gap i} = {i | b ∈ p.gap i}ᶜ := by ext; simp [h]
    have hh := ncard_add_ncard_compl {i | b ∈ p.gap i}
    rw [p.degree b h,hc] at hh
    rw [he]
    omega
  obtain ⟨z,hz,hz'⟩ := distribute (fun _ => diff_subset) hs hd
  exact ⟨z,hz,fun i => by rw [hz']; exact p.span i⟩

theorem CanFill.rows {ι : Type*} [Finite ι] (h : CanFill R B X n) (hb : R.Base B)
    (hn : R univ = n) (hc : Nat.card ι = n) (ht : t+k = n) :
    ∃ (z : Fin t → ι → α) (x : Fin k → ι → α),
      (∀ a, range (z a) = B) ∧ (∀ a, range (x a) = X a) ∧
      ∀ i, R (range (fun a => z a i) ∪ range (fun a => x a i)) = n := by
  obtain ⟨C,hC,he,⟨p⟩⟩ := h
  letI : Fintype C := hC
  obtain ⟨z,hz,hs⟩ := p.realize hb (ht.trans hn.symm) (he.trans hn.symm)
  let f := (Finite.equivFinOfCardEq hc).trans (Finite.equivFinOfCardEq he).symm
  exact ⟨fun a i => z a (f i),fun a i => p.extra a (f i),
    fun a => (range_equiv f (z a)).trans (hz a),
    fun a => (range_equiv f (p.extra a)).trans (p.rows a),
    fun i => (hs (f i)).trans hn⟩

end Rota.Delta
