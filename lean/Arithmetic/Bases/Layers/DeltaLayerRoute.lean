import Arithmetic.Bases.Layers.DeltaLayerSlot
import Arithmetic.Bases.Prefix.DeltaGalvin

/-! A separate Galvin coloring at each source layer bounds repeated labels. -/
noncomputable section
open scoped Classical
open Set Function Rota.Delta.Pave Rota.Delta.Omit
namespace Rota.Delta.Layer

variable {α γ ι : Type*} {u : α → γ} {r : γ → ℕ} {s t : γ} {B : ι → Set α}
variable {R : Route ι r} {V : ι → Slot r → α} {S : Set α}

lemma full_row {f : Slot r → α} (h : ∀ s, BijOn (fun a ↦ f ⟨s,a⟩) univ (part u S s)) :
    BijOn f univ S := by
  refine ⟨fun a _ ↦ ((h a.1).mapsTo (mem_univ a.2)).1,?_,?_⟩
  · rintro ⟨s,a⟩ _ ⟨w,b⟩ _ he
    have hs : s = w := ((h s).mapsTo (mem_univ a)).2.symm.trans
      ((congrArg u he).trans ((h w).mapsTo (mem_univ b)).2)
    subst w
    exact congrArg (Sigma.mk s) ((h s).injOn (mem_univ _) (mem_univ _) he)
  intro x hx
  obtain ⟨a,_,he⟩ := (h (u x)).surjOn ⟨hx,rfl⟩
  exact ⟨⟨u x,a⟩,mem_univ _,he⟩

structure Routed (u : α → γ) (B : ι → Set α) (R : Route ι r)
    (V : ι → Slot r → α) : Prop where
  row : ∀ i, BijOn (V i) univ (B i)
  source : ∀ i a, u (V i a) = a.1
  distinct : ∀ i a j b, V i a = V j b → R.send i a = R.send j b → (i,a) = (j,b)

lemma Routed.inj (h : Routed u B R V) (i : ι) : Injective (V i) :=
  fun _ _ he ↦ (h.row i).injOn (mem_univ _) (mem_univ _) he

lemma row_degree (ι : Type*) (d : ℕ) (i : ι) :
    {x : ι × Fin d | x.1 = i}.ncard = d := by
  rw [show {x : ι × Fin d | x.1 = i} = ({i} ×ˢ univ : Set (ι × Fin d)) by ext; simp,
    ncard_prod,ncard_singleton,ncard_univ,Nat.card_fin,one_mul]

variable [Fintype ι] [Fintype γ]

lemma Route.source_color (R : Route ι r) (hs : 0 < r s)
    (hc : ∀ i, (part u (B i) s).ncard = r s) :
    ∃ f : ι → Fin (r s) → α, (∀ i, BijOn (f i) univ (part u (B i) s)) ∧
      ∀ i a j b, f i a = f j b → R.send i ⟨s,a⟩ = R.send j ⟨s,b⟩ → (i,a) = (j,b) := by
  let dest : ι × Fin (r s) → {a // a ≠ R.mark s} :=
    fun x ↦ ⟨R.send x.1 ⟨s,x.2⟩,R.avoid _ _⟩
  have h (a : {a // a ≠ R.mark s}) : {x | dest x = a}.ncard = r s := by
    have he : BijOn (Prod.snd (α:=ι) (β:=Fin (r s))) {x | dest x = a} univ := by
      refine ⟨fun _ _ ↦ mem_univ _,?_,?_⟩
      · rintro ⟨i,b⟩ hi ⟨j,c⟩ hj hh
        change b = c at hh
        subst c
        exact Prod.ext ((R.unique ⟨s,b⟩ a.val a.property).unique
          (congrArg Subtype.val hi) (congrArg Subtype.val hj)) rfl
      intro b _
      obtain ⟨i,hi,_⟩ := R.unique ⟨s,b⟩ a.val a.property
      exact ⟨⟨i,b⟩,Subtype.ext hi,rfl⟩
    rw [card he,ncard_univ,Nat.card_fin]
  obtain ⟨g,hg,hd⟩ := Galvin.color Prod.fst dest (fun i ↦ part u (B i) s) hs
    (row_degree ι (r s)) h hc
  refine ⟨fun i a ↦ g (i,a),?_,?_⟩
  · intro i
    have hb : BijOn (fun a ↦ (i,a)) univ {x : ι × Fin (r s) | x.1 = i} := by
      refine ⟨fun _ _ ↦ rfl,fun _ _ _ _ he ↦ congrArg Prod.snd he,?_⟩
      rintro ⟨j,a⟩ hj
      exact ⟨a,mem_univ _,Prod.ext (Eq.symm hj) rfl⟩
    exact (hg i).comp hb
  exact fun i a j b he hs ↦ hd (dest (j,b)) (Subtype.ext hs) rfl he

theorem route (R : Route ι r) (hr : ∀ s, 0 < r s)
    (hc : ∀ i s, (part u (B i) s).ncard = r s) :
    ∃ V, Routed u B R V := by
  choose f hf hd using fun s ↦ R.source_color (hr s) (fun i ↦ hc i s)
  let V := fun i (a : Slot r) ↦ f a.1 i a.2
  have hu (i : ι) (a : Slot r) : u (V i a) = a.1 :=
    ((hf a.1 i).mapsTo (mem_univ a.2)).2
  refine ⟨V,fun i ↦ full_row (fun s ↦ hf s i),hu,?_⟩
  rintro i ⟨s,a⟩ j ⟨w,b⟩ he hs
  have hh : s = w := (hu _ _).symm.trans ((congrArg u he).trans (hu _ _))
  subst w
  exact congrArg (fun x : ι × Fin (r s) ↦ (x.1,(⟨s,x.2⟩ : Slot r))) (hd s _ _ _ _ he hs)

end Rota.Delta.Layer
