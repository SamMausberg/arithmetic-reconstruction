import Arithmetic.Bases.Layers.DeltaLayerBatch
import Arithmetic.Bases.Prefix.DeltaOmit

/-!
# A universal last row with fixed layer quotas

The rows are arbitrary sets of labels with common layer counts. A single
arrangement accepts any further row with those counts, even with arbitrary
overlaps among the supplied sets or with the final row.
-/
noncomputable section
open scoped Classical
open Set Function Rota.Delta.Pave Rota.Delta.Omit
namespace Rota.Delta.Layer

def group {α γ ι : Type*} {r : γ → ℕ} (A : ι → Slot r → α) (t : γ) :=
  fun i a ↦ A i ⟨t,a⟩

def labels {α γ ι : Type*} {r : γ → ℕ} (A : ι → Slot r → α) (a : Slot r) :=
  range fun i ↦ A i a

structure Plan {α γ ι : Type*} (u : α → γ) (r : γ → ℕ)
    (B : ι → Set α) (A : ι → Slot r → α) : Prop where
  row : ∀ i, BijOn (A i) univ (B i)
  col : ∀ a, Injective (fun i ↦ A i a)
  count : ∀ a s, (part u (labels A a) s).ncard = quota r a.1 s
  good : ∀ t, Good (slice u (group A t) t) univ

variable {α γ ι : Type*} {u : α → γ} {r : γ → ℕ} {s t : γ} {B : ι → Set α}
variable {R : Route ι r} {V : ι → Slot r → α}
variable {A : ι → Slot r → α} {Y : Set α}

lemma Routed.assemble (h : Routed u B R V)
    (ha : ∀ t i, BijOn (group A t i) univ (batch R V t i)) (i : ι) :
    BijOn (A i) univ (B i) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨t,a⟩ _
    obtain ⟨b,_,he⟩ := batch_mem.mp ((ha t i).mapsTo (mem_univ a))
    change V i b = A i ⟨t,a⟩ at he
    exact he ▸ (h.row i).mapsTo (mem_univ b)
  · rintro ⟨s,a⟩ _ ⟨t,b⟩ _ he
    obtain ⟨p,hp,h₁⟩ := batch_mem.mp ((ha s i).mapsTo (mem_univ a))
    obtain ⟨q,hq,h₂⟩ := batch_mem.mp ((ha t i).mapsTo (mem_univ b))
    have hh : p = q := h.inj i (h₁.trans (he.trans h₂.symm))
    have hs : s = t := hp.symm.trans ((congrArg (fun x ↦ (R.p i x).1) hh).trans hq)
    cases hs
    exact congrArg (Sigma.mk s) ((ha s i).injOn (mem_univ _) (mem_univ _) he)
  intro x hx
  obtain ⟨b,_,hb⟩ := (h.row i).surjOn hx
  obtain ⟨a,_,he⟩ := (ha (R.p i b).1 i).surjOn (batch_mem.mpr ⟨b,rfl,hb⟩)
  exact ⟨⟨_,a⟩,mem_univ _,he⟩

lemma Plan.mem (h : Plan u r B A) (i : ι) (a : Slot r) : A i a ∈ B i :=
  (h.row i).mapsTo (mem_univ a)

variable [Fintype ι]

lemma Plan.normal (h : Plan u r B A) (t : γ) : Normal (slice u (group A t) t) := by
  intro j
  refine ⟨(finite_range _).subset part_sub,?_⟩
  change (part u (labels A ⟨t,j⟩) t).ncard + 1 = r t
  rw [h.count]
  have := j.isLt
  simp only [quota,if_true]
  omega

lemma Plan.complete (h : Plan u r B A) (hr : ∀ s, 0 < r s)
    (hy : ∀ s, (part u Y s).ncard = r s) :
    ∃ y : Slot r → α, BijOn y univ Y ∧
      ∀ a, u (y a) = a.1 ∧ y a ∉ labels A a ∧
        ∀ s, (part u (insert (y a) (labels A a)) s).ncard = r s := by
  choose f hf hg using fun t ↦ (h.good t).complete (hr t) (h.normal t) (hy t)
  let y := fun a : Slot r ↦ f a.1 a.2
  refine ⟨y,full_row hf,?_⟩
  intro a
  have hv : u (y a) = a.1 := ((hf a.1).mapsTo (mem_univ a.2)).2
  have hn : y a ∉ labels A a := fun hh ↦ hg a.1 a.2 ⟨hh,hv⟩
  refine ⟨hv,hn,?_⟩
  intro s
  by_cases hs : s = a.1
  · subst s
    have he : part u (insert (y a) (labels A a)) a.1 =
        insert (y a) (part u (labels A a) a.1) := by
      ext x
      by_cases hh : x = y a <;> simp [part,hh,hv]
    rw [he,ncard_insert_of_notMem (show y a ∉ part u (labels A a) a.1 from fun hx ↦ hn hx.1)
        ((finite_range _).subset part_sub),
      h.count,quota,if_pos rfl]
    have := hr a.1
    omega
  have he : part u (insert (y a) (labels A a)) s = part u (labels A a) s := by
    ext x
    by_cases hh : x = y a <;> simp [part,hh,hv,Ne.symm hs]
  rw [he,h.count,quota,if_neg hs]

variable [Fintype γ]

theorem plan (hr : ∀ s, 0 < r s) (hn : Fintype.card ι + 1 = ∑ s, r s)
    (hc : ∀ i s, (part u (B i) s).ncard = r s) :
    ∃ A, Plan u r B A := by
  obtain ⟨p,hp⟩ := rotate ι (Slot r) (hn.trans (slot_card r).symm)
  let R : Route ι r := ⟨p,fun t ↦ ⟨t,⟨0,hr t⟩⟩,fun _ ↦ rfl,hp⟩
  obtain ⟨V,hV⟩ := route R hr hc
  choose C hC hg using fun t ↦ hV.arrange (hr t)
  let A := fun i (a : Slot r) ↦ C a.1 i a.2
  refine ⟨A,hV.assemble (fun t ↦ (hC t).proper.row),?_,?_,hg⟩
  · exact fun a ↦ (hC a.1).proper.col a.2
  exact fun a ↦ (hC a.1).count a.2

theorem universal (hr : ∀ s, 0 < r s) (hn : Fintype.card ι + 1 = ∑ s, r s)
    (hc : ∀ i s, (part u (B i) s).ncard = r s) :
    ∃ A, Plan u r B A ∧
      ∀ Y, (∀ s, (part u Y s).ncard = r s) →
      ∃ y : Slot r → α, BijOn y univ Y ∧
        ∀ a, u (y a) = a.1 ∧ y a ∉ labels A a ∧
          ∀ s, (part u (insert (y a) (labels A a)) s).ncard = r s := by
  obtain ⟨A,h⟩ := plan hr hn hc
  exact ⟨A,h,fun _ ↦ h.complete hr⟩

end Rota.Delta.Layer
