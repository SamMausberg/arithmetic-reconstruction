import Arithmetic.Bases.Layers.DeltaLayerRoute
import Arithmetic.Bases.Layers.DeltaLayerPlace

/-! Batch the routed labels at their destinations with controlled multiplicity. -/
noncomputable section
open scoped Classical
open Set Function Rota.Delta.Pave Rota.Delta.Omit
namespace Rota.Delta.Layer

variable {α γ ι : Type*} {u : α → γ} {r : γ → ℕ} {s t : γ} {B : ι → Set α}
variable {R : Route ι r} {V : ι → Slot r → α}

abbrev Tag (R : Route ι r) (t : γ) := {e : ι × Slot r // (R.p e.1 e.2).1 = t}

def first (e : Tag R t) := e.val.1

def value (V : ι → Slot r → α) (e : Tag R t) := V e.val.1 e.val.2

def batch (R : Route ι r) (V : ι → Slot r → α) (t : γ) (i : ι) :=
  value V '' {e : Tag R t | first e = i}

lemma batch_mem {x : α} {i : ι} :
    x ∈ batch R V t i ↔ ∃ a, (R.p i a).1 = t ∧ V i a = x := by
  constructor
  · rintro ⟨⟨⟨j,a⟩,h⟩,he,hv⟩
    change j = i at he
    subst j
    exact ⟨a,h,hv⟩
  rintro ⟨a,h,rfl⟩
  exact ⟨⟨⟨i,a⟩,h⟩,rfl,rfl⟩

lemma Routed.batch_bij (h : Routed u B R V) (t : γ) (i : ι) :
    BijOn (value V) {e : Tag R t | first e = i} (batch R V t i) := by
  apply InjOn.bijOn_image
  rintro ⟨⟨j,a⟩,h₁⟩ hj ⟨⟨k,b⟩,h₂⟩ hk he
  change j = i at hj
  change k = i at hk
  subst j k
  exact Subtype.ext (Prod.ext rfl (h.inj i he))

lemma tag_degree (R : Route ι r) (t : γ) (i : ι) :
    {e : Tag R t | first e = i}.ncard = r t := by
  rw [← group_card r t]
  apply card (f:=fun e : Tag R t ↦ R.p i e.val.2)
  refine ⟨?_,?_,?_⟩
  · rintro ⟨⟨j,a⟩,h⟩ hj
    change j = i at hj
    subst j
    exact h
  · rintro ⟨⟨j,a⟩,h⟩ hj ⟨⟨k,b⟩,h'⟩ hk he
    exact Subtype.ext (Prod.ext (Eq.trans hj (Eq.symm hk)) ((R.p i).injective he))
  intro b hb
  obtain ⟨a,rfl⟩ := (R.p i).surjective b
  exact ⟨⟨⟨i,a⟩,hb⟩,rfl,rfl⟩

variable [Fintype ι] [Fintype γ]

omit [Fintype ι] in
lemma Routed.cap (h : Routed u B R V) (t : γ) (x : α) :
    {e : Tag R t | value V e = x}.ncard ≤ quota r (u x) t := by
  have hc := except_card r (R.mark (u x)) t
  rw [R.origin] at hc
  rw [← hc]
  refine ncard_le_ncard_of_injOn (fun e : Tag R t ↦ R.send e.val.1 e.val.2) ?_ ?_
  · rintro ⟨⟨i,a⟩,ht⟩ he
    have hs : u x = a.1 := (congrArg u (Eq.symm he)).trans (h.source i a)
    rw [hs]
    exact ⟨(R.dest i a).trans ht,R.avoid _ _⟩
  exact fun _ hx _ hy he ↦ Subtype.ext (h.distinct _ _ _ _ (Eq.trans hx (Eq.symm hy)) he)

lemma Routed.rare (h : Routed u B R V) (hr : 0 < r t) : Rare u r t (batch R V t) := by
  intro x hx
  have hs : {i | x ∈ batch R V t i} ⊆ first '' {e : Tag R t | value V e = x} := by
    rintro i ⟨e,he,hv⟩
    exact ⟨e,hv,he⟩
  refine ((ncard_le_ncard hs).trans ((ncard_image_le).trans (h.cap t x))).trans_lt ?_
  rw [hx,quota,if_pos rfl]
  omega

omit [Fintype γ] in
lemma Routed.total (h : Routed u B R V) (t s : γ) :
    {e : Tag R t | u (value V e) = s}.ncard = r t * quota r t s := by
  let X := {x : ι × Fin (r s) | (R.p x.1 ⟨s,x.2⟩).1 = t}
  have he : X.ncard = {e : Tag R t | u (value V e) = s}.ncard := by
    refine ncard_congr (fun x hx ↦ (⟨⟨x.1,⟨s,x.2⟩⟩,hx⟩ : Tag R t))
      (fun x _ ↦ h.source _ _) ?_ ?_
    · intro x y _ _ hh
      have ht := Prod.mk.inj (congrArg Subtype.val hh)
      exact Prod.ext ht.1 (mk_inj s ht.2)
    rintro ⟨⟨i,⟨w,a⟩⟩,hw⟩ hs
    have ht : w = s := (h.source i ⟨w,a⟩).symm.trans hs
    subst w
    exact ⟨⟨i,a⟩,hw,rfl⟩
  rw [← he,count_prod']
  have ht (a : Fin (r s)) : {i | (i,a) ∈ X}.ncard = quota r s t := R.count ⟨s,a⟩ t
  simp only [ht,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  by_cases hh : s = t
  · subst s
    rfl
  rw [quota,quota,if_neg hh,if_neg (Ne.symm hh),mul_comm]

theorem Routed.arrange (h : Routed u B R V) (hr : 0 < r t) :
    ∃ A, Local u r t (batch R V t) A ∧ Good (slice u A t) univ := by
  have hm (x : α) : {e : Tag R t | value V e = x}.ncard ≤ r t :=
    (h.cap t x).trans (by unfold quota; split <;> omega)
  obtain ⟨A,hA⟩ := place first (value V) (h.batch_bij t) (tag_degree R t) (h.total t) hm
  exact hA.improve hr (h.rare hr)

end Rota.Delta.Layer
