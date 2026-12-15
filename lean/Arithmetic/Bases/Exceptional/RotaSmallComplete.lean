import Arithmetic.Bases.Exceptional.RotaSmallGraph

/-! # Translating a triangle decomposition back to a basis arrangement -/
noncomputable section
open scoped Classical
namespace Rota.Small
open Triangle
variable {α X ι : Type*} {p : α → X} {c b w : α → ι} {n : ℕ} {T : Set X}
    {Q : ι → ι → (Tᶜ : Set X) → Prop}

structure Assigned (T : Set X) (p : α → X) (c b : α → ι)
    (Q : ι → ι → (Tᶜ : Set X) → Prop) (w : α → ι) : Prop where
  keep : ∀ x, p x ∈ T → w x = b x
  seat : ∀ x (z : (Tᶜ : Set X)), p x = z.val → Q (c x) (w x) z

lemma assign (h : (openGraph T p c b).Covers Q) : ∃ w, Assigned T p c b Q w := by
  have hx (x : α) : ∃ j, (p x ∈ T → j = b x) ∧
      ∀ z : (Tᶜ : Set X), p x = z.val → Q (c x) j z := by
    by_cases ht : p x ∈ T
    · exact ⟨b x,fun _ ↦ rfl,fun z hz ↦ (z.property (hz ▸ ht)).elim⟩
    let z : (Tᶜ : Set X) := ⟨p x,ht⟩
    obtain ⟨j,hj,_⟩ := h.ca z (c x) ⟨x,rfl,rfl⟩
    exact ⟨j,fun h ↦ (ht h).elim,fun y hy ↦ (show z = y from Subtype.ext hy) ▸ hj⟩
  choose w hw hs using hx
  exact ⟨w,hw,hs⟩

lemma Assigned.unfilled (a : Assigned T p c b Q w)
    (h : (openGraph T p c b).Covers Q) (x : α) (hx : p x ∉ T) :
    ¬ filled T p c b (c x) (w x) :=
  (h.edges _ _ _ (a.seat x ⟨p x,hx⟩ rfl)).1

lemma Assigned.rainbow (a : Assigned T p c b Q w) (h : (openGraph T p c b).Covers Q)
    (hc : Seats p c n) (s : Seated T p c b) (j : ι) : Set.InjOn c (fiber w j) := by
  intro x hx y hy he
  have hw : w x = w y := (show w x = j from hx).trans (show w y = j from hy).symm
  by_cases hxt : p x ∈ T
  · by_cases hyt : p y ∈ T
    · exact s x hxt y hyt he ((a.keep x hxt).symm.trans (hw.trans (a.keep y hyt)))
    · exact (a.unfilled h y hyt ⟨x,hxt,he,(a.keep x hxt).symm.trans hw⟩).elim
  by_cases hyt : p y ∈ T
  · exact (a.unfilled h x hxt ⟨y,hyt,he.symm,(a.keep y hyt).symm.trans hw.symm⟩).elim
  have hu := a.seat x ⟨p x,hxt⟩ rfl
  have hv := a.seat y ⟨p y,hyt⟩ rfl
  rw [he,hw] at hu
  have hz := (h.ab _ _ (h.edges _ _ _ hu).1).unique hu hv
  exact hc.uniq x y he (congrArg Subtype.val hz)

lemma Assigned.distinct (a : Assigned T p c b Q w) (h : (openGraph T p c b).Covers Q)
    (hc : Seats p c n) (hb : Seats p b n) (j : ι) : Set.InjOn p (fiber w j) := by
  intro x hx y hy he
  have hw : w x = w y := (show w x = j from hx).trans (show w y = j from hy).symm
  by_cases hxt : p x ∈ T
  · exact hb.uniq x y ((a.keep x hxt).symm.trans (hw.trans (a.keep y (he ▸ hxt)))) he
  let z : (Tᶜ : Set X) := ⟨p x,hxt⟩
  have hu := a.seat x z rfl
  have hv := a.seat y z he.symm
  rw [hw] at hu
  exact hc.uniq x y ((h.bc _ _ (h.edges _ _ _ hu).2.1).unique hu hv) he

lemma Assigned.preserve (a : Assigned T p c b Q w) (h : (openGraph T p c b).Covers Q)
    (j : ι) : p '' fiber w j = p '' fiber b j := by
  ext u
  constructor
  · rintro ⟨x,hx,rfl⟩
    by_cases ht : p x ∈ T
    · exact ⟨x,(a.keep x ht).symm.trans hx,rfl⟩
    have hu := a.seat x ⟨p x,ht⟩ rfl
    rw [show w x = j from hx] at hu
    exact (h.edges _ _ _ hu).2.1
  · rintro ⟨x,hx,rfl⟩
    by_cases ht : p x ∈ T
    · exact ⟨x,(a.keep x ht).trans hx,rfl⟩
    let z : (Tᶜ : Set X) := ⟨p x,ht⟩
    obtain ⟨i,hi,_⟩ := h.bc j z ⟨x,hx,rfl⟩
    obtain ⟨y,hy,he⟩ := (h.edges _ _ _ hi).2.2
    have hu := a.seat y z he
    rw [show c y = i from hy] at hu
    exact ⟨y,(h.ca _ _ (h.edges _ _ _ hi).2.2).unique hu hi,he⟩

theorem complete (hc : Seats p c n) (hb : Seats p b n) (s : Seated T p c b)
    (hg : (openGraph T p c b).Decomp) :
    ∃ w : α → ι, (∀ j, Set.InjOn c (fiber w j)) ∧ (∀ j, Set.InjOn p (fiber w j)) ∧
      (∀ j, p '' fiber w j = p '' fiber b j) := by
  obtain ⟨Q,hQ⟩ := hg
  obtain ⟨w,a⟩ := assign hQ
  exact ⟨w,a.rainbow hQ hc s,a.distinct hQ hc hb,a.preserve hQ⟩

end Rota.Small
