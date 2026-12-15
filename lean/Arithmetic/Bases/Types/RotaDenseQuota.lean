import Arithmetic.Bases.Types.RotaDenseFlow
import Arithmetic.Bases.Types.RotaDenseRank
import Mathlib.Algebra.BigOperators.Fin

/-! # Filling exact per-type quotas and prescribing whole columns -/

noncomputable section
open scoped Classical
open Finset
namespace Rota.Dense
open Binary Repeat

variable {α κ ι : Type*} [DecidableEq α] [DecidableEq κ] [Fintype κ] [Fintype ι]
    {n k h s m : ℕ} {c : α → κ} {a : κ → ℕ} {A X Y Z : Finset α}

def Quota (c : α → κ) (a : κ → ℕ) (U : Finset α) : Prop :=
  ∀ u, (U.filter fun x ↦ c x = u).card = a u

lemma fill (hx : X ⊆ A) (hl : ∀ u, (X.filter (fun x ↦ c x = u)).card ≤ a u)
    (hu : ∀ u, a u ≤ (A.filter (fun x ↦ c x = u)).card) :
    ∃ U, X ⊆ U ∧ U ⊆ A ∧ Quota c a U := by
  choose S hs ht hc using fun u ↦ exists_subsuperset_card_eq
    (filter_subset_filter _ hx) (hl u) (hu u)
  refine ⟨univ.biUnion S,?_,?_,?_⟩
  · intro x he
    exact mem_biUnion.mpr ⟨c x,mem_univ _,hs _ (mem_filter.mpr ⟨he,rfl⟩)⟩
  · exact biUnion_subset_iff_forall_subset.mpr fun u _ ↦ (ht u).trans (filter_subset _ _)
  · intro u
    rw [← hc u]
    congr 1
    ext x
    simp only [mem_filter,mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨⟨v,hv⟩,he⟩
      rwa [← he,(mem_filter.mp (ht v hv)).2]
    · intro he
      exact ⟨⟨u,he⟩,(mem_filter.mp (ht u he)).2⟩

omit [Fintype κ] [DecidableEq κ] in
lemma filter_remove (p : α → Prop) [DecidablePred p] (A Y : Finset α) :
    (A.filter p).card - Y.card ≤ ((A \ Y).filter p).card := by
  have he : (A \ Y).filter p = A.filter p \ Y := by ext; simp; grind
  rw [he]
  exact le_card_sdiff _ _

lemma fill_marked (p : Size n k h) (ha : ∀ u, n ≤ k*a u)
    (hx : X ⊆ A) (hd : Disjoint X Y) (hl : X.card ≤ chunk n k)
    (hr : Y.card ≤ chunk n k) (hw : ∀ u, 2*k^2*a u+n ≤ 2*k^2*(A.filter (fun x ↦ c x = u)).card) :
    ∃ U, X ⊆ U ∧ Disjoint U Y ∧ U ⊆ A ∧ Quota c a U := by
  have hu (u : κ) : a u ≤ ((A \ Y).filter (fun x ↦ c x = u)).card := by
    refine le_trans ?_ (filter_remove _ _ _)
    have hi := p.extra (hw u)
    omega
  have hx' : X ⊆ A \ Y := fun _ h ↦ mem_sdiff.mpr ⟨hx h,disjoint_left.mp hd h⟩
  obtain ⟨U,hU,hs,hq⟩ := fill hx' (fun u ↦ (card_filter_le _ _).trans
    (hl.trans (p.slice (ha u)))) hu
  exact ⟨U,hU,disjoint_left.mpr (fun _ h ↦ (mem_sdiff.mp (hs h)).2),hs.trans sdiff_subset,hq⟩

omit [Fintype κ] [DecidableEq κ] in
lemma freq_le (V : ι → Finset α) (x : α) : freq V x ≤ Fintype.card ι := by
  simp only [freq,sum_boole,Nat.cast_id]
  exact (card_filter_le _ _).trans_eq card_univ

omit [Fintype κ] in
lemma sum_filter_freq (V : ι → Finset α) (hv : ∀ j, V j ⊆ A) (u : κ) (c : α → κ) :
    ∑ x ∈ A.filter (fun x ↦ c x = u), freq V x =
      ∑ j, ((V j).filter (fun x ↦ c x = u)).card := by
  unfold freq
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_boole,Nat.cast_id]
  congr 1
  ext x
  simp
  exact ⟨fun h ↦ ⟨h.2,h.1.2⟩,fun h ↦ ⟨⟨hv j h.1,h.2⟩,h.1⟩⟩

omit [Fintype κ] in
lemma sum_quota_freq (V : ι → Finset α) (hv : ∀ j, V j ⊆ A) (hq : ∀ j, Quota c a (V j))
    (u : κ) : ∑ x ∈ A.filter (fun x ↦ c x = u), freq V x = Fintype.card ι*a u := by
  rw [sum_filter_freq V hv]
  simp_rw [show ∀ j, ((V j).filter (fun x ↦ c x = u)).card = a u from fun j ↦ hq j u]
  rw [sum_const,card_univ,smul_eq_mul]

lemma quota_sequence (A : Finset α) (m : ℕ) (f : α → ℕ)
    (hf : ∀ x ∈ A, f x ≤ m) (hs : ∀ u, ∑ x ∈ A.filter (fun x ↦ c x = u), f x = m * a u) :
    ∃ V : Fin m → Finset α, (∀ j, V j ⊆ A) ∧ (∀ j, Quota c a (V j)) ∧
      ∀ x ∈ A, freq V x = f x := by
  induction m generalizing f with
  | zero =>
    refine ⟨Fin.elim0,fun j ↦ j.elim0,fun j ↦ j.elim0,fun x hx ↦ ?_⟩
    simpa [freq] using (Nat.eq_zero_of_le_zero (hf x hx)).symm
  | succ m ih =>
    let X := A.filter (fun x ↦ f x = m+1)
    let Y := A.filter (fun x ↦ 0 < f x)
    have hx : X ⊆ Y := by
      intro x h
      have ht := mem_filter.mp h
      exact mem_filter.mpr ⟨ht.1,ht.2.symm ▸ Nat.succ_pos m⟩
    let T (u : κ) := A.filter fun x ↦ c x = u
    have hl (u : κ) : (X.filter (fun x ↦ c x = u)).card ≤ a u := by
      let U := X.filter fun x ↦ c x = u
      have hh : U ⊆ T u := filter_subset_filter _ (filter_subset _ _)
      have hm : U.card * (m+1) = ∑ x ∈ U, f x := by
        rw [← smul_eq_mul,← sum_const]
        exact sum_congr rfl fun x hx ↦ (mem_filter.mp (mem_filter.mp hx).1).2.symm
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos m)
      rw [mul_comm (a u),← hs,hm]
      exact sum_le_sum_of_subset hh
    have hu (u : κ) : a u ≤ (Y.filter (fun x ↦ c x = u)).card := by
      let U := Y.filter fun x ↦ c x = u
      have hh : U ⊆ T u := filter_subset_filter _ (filter_subset _ _)
      have hm : (∑ x ∈ U, f x) = ∑ x ∈ T u, f x := by
        refine sum_subset hh fun x hx hn ↦ ?_
        have ht := mem_filter.mp hx
        exact Nat.eq_zero_of_not_pos fun he ↦ hn (mem_filter.mpr
          ⟨mem_filter.mpr ⟨ht.1,he⟩,ht.2⟩)
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos m)
      rw [← hs,← hm,mul_comm (m+1),← smul_eq_mul,← sum_const]
      exact sum_le_sum fun x hx ↦ hf x (mem_filter.mp (hh hx)).1
    obtain ⟨Z,hz,hy,hq⟩ := fill hx hl hu
    have ha : Z ⊆ A := hy.trans (filter_subset _ _)
    let g (x : α) := f x - if x ∈ Z then 1 else 0
    have hg (x : α) (h : x ∈ A) : g x ≤ m := by
      have he := hf x h
      have h1 : f x = m+1 → x ∈ Z := fun e ↦ hz (mem_filter.mpr ⟨h,e⟩)
      unfold g
      by_cases hz : x ∈ Z
      · rw [if_pos hz]; omega
      · have hne := mt h1 hz
        rw [if_neg hz]
        omega
    have he (x : α) : (if x ∈ Z then 1 else 0) + g x = f x := by
      unfold g
      by_cases hx : x ∈ Z
      · have hi := (mem_filter.mp (hy hx)).2
        rw [if_pos hx]
        omega
      · simp [hx]
    have ht (u : κ) : ∑ x ∈ A.filter (fun x ↦ c x = u), g x = m * a u := by
      have hs' := hs u
      rw [← show (fun x ↦ (if x ∈ Z then 1 else 0) + g x) = f from funext he,
        sum_add_distrib,sum_boole,Nat.cast_id] at hs'
      have hz : (T u).filter (· ∈ Z) = Z.filter (fun x ↦ c x = u) := by
        ext x
        simp [T]
        exact ⟨fun h ↦ ⟨h.2,h.1.2⟩,fun h ↦ ⟨⟨ha h.1,h.2⟩,h.1⟩⟩
      change ((T u).filter (· ∈ Z)).card + _ = _ at hs'
      rw [hz,hq u,add_mul,one_mul] at hs'
      omega
    obtain ⟨V,hv,hq',hc⟩ := ih g hg ht
    let W := Fin.cases (motive := fun _ : Fin (m+1) ↦ Finset α) Z V
    refine ⟨W,?_,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact ha
      | succ j => exact hv j
    · intro j
      cases j using Fin.cases with
      | zero => exact hq
      | succ j => exact hq' j
    · intro x h
      rw [freq,Fin.sum_univ_succ]
      change (if x ∈ Z then 1 else 0) + freq V x = f x
      rw [hc x h,he]

end Rota.Dense
