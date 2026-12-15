import Arithmetic.Bases.Arrays.RotaRegularMatch
import Arithmetic.Bases.Arrays.RotaPartial
import Mathlib.Tactic.Linarith

/-!
# Finding a light column which shares no designated colour

There are t+1 designated labels per row at most. The cap 2t+1 allows
us to use a single symmetric exchange at any duplicate.
-/
noncomputable section
namespace Rota.SparseRows
open Matroid Set Regular Partial
open scoped Classical
variable {α ι : Type*} {M : Matroid α} {c b : α → ι} {T : Set α}
  {j l : ι} {x y z : α} {t : ℕ}

def loadCap (T : Set α) (b : α → ι) (t : ℕ) : Prop :=
  ∀ j, (part T b j).ncard ≤ 2*t+1

def rowsAt (T : Set α) (c b : α → ι) (j : ι) : Set ι := c '' part T b j

variable [Fintype α] [Fintype ι]

private lemma total_le (hrow : ∀ i, (part T c i).ncard ≤ t+1) (I : Set ι) :
    {x | x ∈ T ∧ c x ∈ I}.ncard ≤ I.ncard * (t+1) := by
  have h := count_on T c I.toFinset
  simp only [Set.mem_toFinset] at h
  rw [h,Set.ncard_eq_toFinset_card']
  exact (Finset.sum_le_sum (s:=I.toFinset) (fun i _ => hrow i)).trans_eq
    (by rw [Finset.sum_const,smul_eq_mul])

private lemma crowded (hrow : ∀ i, (part T c i).ncard ≤ t+1)
    (I : Set ι) (h : I = rowsAt T c b j)
    (hd : x ∈ part T b j) (hd' : y ∈ part T b j) (hne : x ≠ y) (he : c x = c y) :
    I.ncard + 1 ≤ (part T b j).ncard ∧
      (b '' {z | z ∈ T ∧ c z ∈ I}).ncard ≤ I.ncard * t := by
  let U := part T b j
  let D := {z | z ∈ T ∧ c z ∈ I}
  have hu : U ⊆ D := fun z hz => ⟨hz.1,h.symm ▸ (show c z ∈ rowsAt T c b j from ⟨z,hz,rfl⟩)⟩
  have hsub : I ⊆ c '' (U \ {x}) := by
    rw [h]
    rintro _ ⟨z,hz,rfl⟩
    by_cases hx : z = x
    · subst z
      exact ⟨y,⟨hd',hne.symm⟩,he.symm⟩
    exact ⟨z,⟨hz,hx⟩,rfl⟩
  have hi : I.ncard ≤ (U \ {x}).ncard := le_trans (Set.ncard_le_ncard hsub) Set.ncard_image_le
  have hq : I.ncard + 1 ≤ U.ncard := by
    have := Set.ncard_diff_singleton_add_one (show x ∈ U from hd)
    omega
  refine ⟨hq,?_⟩
  have hs : b '' D ⊆ insert j (b '' (D \ U)) := by
    rintro _ ⟨z,hz,rfl⟩
    by_cases hz' : b z = j
    · exact Or.inl hz'
    exact Or.inr ⟨z,⟨hz,fun hv => hz' hv.2⟩,rfl⟩
  have h₁ := (Set.ncard_le_ncard hs).trans (Set.ncard_insert_le _ _)
  have h₂ : (b '' (D \ U)).ncard ≤ (D \ U).ncard := Set.ncard_image_le
  have h₃ := Set.ncard_diff_add_ncard_of_subset hu
  have h₄ : D.ncard ≤ I.ncard * (t+1) := total_le hrow I
  rw [Nat.mul_succ] at h₄
  change (b '' D).ncard ≤ _
  omega

private lemma estimate {m q : ℕ} (ht : 0 < t) (hw : 4*t*t ≤ m+1)
    (hq : q ≤ 2*t) (h : m * (2*t+1) + q * (t+1) ≤ m * (t+1) + q * t * (2*t+1)) :
    False := by
  have hu : t+1 ≤ t * (2*t+1) := by nlinarith
  have hs := Nat.mul_le_mul_left t hw
  have h₁ := Nat.mul_le_mul_right (2*t-q) hu
  have h₂ := Nat.sub_add_cancel hq
  nlinarith only [h,h₁,hs,ht,congrArg (fun u => u * (t+1)) h₂,
    congrArg (fun u => u * t * (2*t+1)) h₂]

theorem neighbor (hrow : ∀ i, (part T c i).ncard ≤ t+1)
    (hb : loadCap T b t) (hw : 4*t*t ≤ Fintype.card ι+1)
    (hd : x ∈ part T b j) (hd' : y ∈ part T b j) (hne : x ≠ y) (he : c x = c y) :
    ∃ l, l ≠ j ∧ (part T b l).ncard < 2*t+1 ∧ Disjoint (rowsAt T c b j) (rowsAt T c b l) := by
  let I := rowsAt T c b j
  let D := {z | z ∈ T ∧ c z ∈ I}
  let V := b '' D
  have hi : c x ∈ I := ⟨x,hd,rfl⟩
  have hj : j ∈ V := ⟨x,⟨hd.1,hi⟩,hd.2⟩
  obtain ⟨h₁,h₂⟩ := crowded hrow I rfl hd hd' hne he
  have ht : 0 < t := by
    have := (Set.ncard_pos (Set.toFinite I)).mpr (show I.Nonempty from ⟨_,hi⟩)
    have := hb j
    omega
  by_contra hno
  have hge : ∀ l ∈ Vᶜ, 2*t+1 ≤ (part T b l).ncard := by
    intro l hl
    by_contra! hlt
    apply hno
    refine ⟨l,fun e => hl (e ▸ hj),hlt,Set.disjoint_left.mpr ?_⟩
    rintro _ h ⟨z,hz,rfl⟩
    exact hl ⟨z,⟨hz.1,h⟩,hz.2⟩
  have hs : {x | x ∈ T ∧ b x ∈ Vᶜ} ⊆ {x | x ∈ T ∧ c x ∈ Iᶜ} := by
    rintro z ⟨hz,h⟩
    exact ⟨hz,fun hi => h ⟨z,⟨hz,hi⟩,rfl⟩⟩
  have hf : (Vᶜ).ncard * (2*t+1) ≤ (Iᶜ).ncard * (t+1) := by
    apply le_trans _ ((Set.ncard_le_ncard hs).trans (total_le hrow Iᶜ))
    have ha := count_on T b (Vᶜ).toFinset
    simp only [Set.mem_toFinset] at ha
    rw [ha,Set.ncard_eq_toFinset_card']
    simpa only [Finset.sum_const,smul_eq_mul] using
      Finset.sum_le_sum (s:=(Vᶜ).toFinset) (fun i h => hge i (Set.mem_toFinset.mp h))
  have hV := Set.ncard_add_ncard_compl V
  have hI := Set.ncard_add_ncard_compl I
  rw [Nat.card_eq_fintype_card] at hV hI
  have hv : V.ncard ≤ I.ncard * t := h₂
  apply estimate (q:=I.ncard) ht hw (by have := hb j; omega)
  nlinarith only [hf,Nat.mul_le_mul_right (2*t+1) hv,congrArg (fun u => u * (2*t+1)) hV,
    congrArg (fun u => u * (t+1)) hI]

end Rota.SparseRows
