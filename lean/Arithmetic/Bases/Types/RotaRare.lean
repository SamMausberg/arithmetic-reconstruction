import Arithmetic.Bases.Exceptional.RotaSmall
import Arithmetic.Bases.Arrays.RotaRegularMatch
import Mathlib.Tactic.Linarith

/-!
# Finishing a partial packing on the rare points

The number of designated points may be arbitrarily large relative to the
rank. We only use the maximal number in an input or output basis and a
lower bound on the multiplicities of the remaining points.
-/

noncomputable section
open scoped Classical
namespace Rota
open Set Triangle

namespace Small

variable {α X ι : Type*} [Fintype ι] {p : α → X} {c b : α → ι}
    {T : Set X} {n δ : ℕ}

private lemma many_positions (hι : Fintype.card ι = n)
    (ht : ∀ i, {x | p x ∈ T ∧ c x = i}.ncard ≤ δ)
    [Fintype α] (i : ι) : n ≤ {j | ¬ filled T p c b i j}.ncard + δ := by
  have he : {j | filled T p c b i j} = b '' {x | p x ∈ T ∧ c x = i} := by
    ext j
    exact ⟨fun ⟨x,ht',hc,hb⟩ => ⟨x,⟨ht',hc⟩,hb⟩,fun ⟨x,⟨ht',hc⟩,hb⟩ => ⟨x,ht',hc,hb⟩⟩
  have hm := count_missing (filled T p c b i)
  rw [hι, he] at hm
  have hu : (b '' {x | p x ∈ T ∧ c x = i}).ncard ≤ δ := le_trans ncard_image_le (ht i)
  omega

variable [Fintype α] [Fintype X]

private lemma support_upper (hc : Seats p c n) (hι : Fintype.card ι = n)
    (hn : 0 < n) (hd : 2*δ ≤ n)
    (hfreq : ∀ z ∉ T, n ≤ (fiber p z).ncard + δ) :
    Fintype.card (Tᶜ : Set X) ≤ n + 2*δ := by
  let I := (Tᶜ : Set X).toFinset
  have hu : (∑ z ∈ I, (fiber p z).ncard) ≤ n*n := by
    rw [← hc.card hι, ← total p]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hsum : (∑ _ ∈ I, n) ≤ ∑ z ∈ I, ((fiber p z).ncard + δ) :=
    Finset.sum_le_sum (fun z hz => hfreq z (Set.mem_toFinset.mp hz))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul] at hsum
  have hi : I.card = Fintype.card (Tᶜ : Set X) := by
    rw [← Set.ncard_eq_toFinset_card', ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [← hi]
  by_contra! h
  have hmul := Nat.mul_lt_mul_of_pos_right h (show 0 < n-δ by omega)
  have he : n-δ+δ = n := by omega
  nlinarith only [hmul,hsum,hu,Nat.mul_le_mul_left δ hd,
    congrArg (fun x => (n+2*δ)*x) he, congrArg (fun x => I.card*x) he]

lemma open_decomp (hc : Seats p c n) (hb : Seats p b n) (s : Seated T p c b)
    (hι : Fintype.card ι = n) (hn : 0 < n) (hd : 2*10^9*δ ≤ n)
    (hfreq : ∀ z ∉ T, n ≤ (fiber p z).ncard + δ)
    (hrow : ∀ i, {x | p x ∈ T ∧ c x = i}.ncard ≤ δ)
    (hcol : ∀ j, {x | p x ∈ T ∧ b x = j}.ncard ≤ δ) :
    (openGraph T p c b).Decomp := by
  have hlow : n ≤ Fintype.card (Tᶜ : Set X) + 2*δ := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
    have hl := many_positions (b := b) hι hrow i
    rw [hc.degree s hι] at hl
    have hu := ncard_le_card {z : (Tᶜ : Set X) | z.val ∈ p '' fiber c i}
    rw [Nat.card_eq_fintype_card] at hu
    omega
  refine dense_decomposition (d := 2*δ) _ hι hι
    (support_upper hc hι hn (by omega) hfreq) hlow (by omega) (balance hc hb s hι) ?_
  constructor
  · intro i
    exact (many_positions (b := b) hι hrow i).trans (Nat.add_le_add_left (by omega) _)
  · intro j
    have hl := many_positions (b := c) hι hcol j
    rw [hb.degree s.symm hι] at hl
    exact hl.trans (Nat.add_le_add_left (by omega) _)
  · intro z
    have hl := hfreq z.val z.property
    rw [← hc.point z.val] at hl
    exact hl.trans (Nat.add_le_add_left (by omega) _)

end Small

open Small

variable {β ι : Type*} [Fintype ι]

theorem rare_from_columns (M : Matroid β) (B : ι → Set β) (hB : ∀ i, M.IsBase (B i))
    (n δ : ℕ) (hι : Fintype.card ι = n) (hr : M.eRank = n) (hn : 0 < n)
    (hd : 2*10^9*δ ≤ n) (T : Set β)
    (hfreq : ∀ x ∈ ⋃ i, B i, x ∉ T → n ≤ {i | x ∈ B i}.ncard + δ)
    (b : Labels B → ι) (hi : ∀ j, InjOn point (fiber b j))
    (hb : ∀ j, M.IsBase (point '' fiber b j))
    (hs : ∀ x : Labels B, point x ∈ T → ∀ y : Labels B, point y ∈ T →
      b x = b y → x.1 = y.1 → x = y)
    (hrow : ∀ i, {x : Labels B | point x ∈ T ∧ x.1 = i}.ncard ≤ δ)
    (hcol : ∀ j, {x : Labels B | point x ∈ T ∧ b x = j}.ncard ≤ δ) :
    Rearrangement M B := by
  have hf (i : ι) : (B i).Finite :=
    Set.finite_of_encard_eq_coe ((hB i).encard_eq_eRank.trans hr)
  letI : ∀ i, Fintype (B i) := fun i => (hf i).fintype
  let X := ⋃ i, B i
  letI : Fintype X := (Set.finite_iUnion hf).fintype
  let p : Labels B → X := supportPoint
  let U : Set X := Subtype.val ⁻¹' T
  have hc : Seats p Sigma.fst n := seats_of_bases Sigma.fst hr (point_inj_row B)
    (fun i => by rw [row_image]; exact hB i)
  have hb' : Seats p b n := seats_of_bases b hr hi hb
  have he : Seated U p Sigma.fst b := fun x hx y hy hc' hb'' => hs x hx y hy hb'' hc'
  have hfr (z : X) (hz : z ∉ U) : n ≤ (fiber p z).ncard + δ := by
    rw [← hc.point z]
    have heq : {i | z ∈ p '' fiber Sigma.fst i} = {i | z.val ∈ B i} := by
      ext i
      change z ∈ p '' fiber Sigma.fst i ↔ z.val ∈ B i
      rw [← row_image B i]
      exact ⟨fun ⟨x,hx,he'⟩ => ⟨x,hx,congrArg Subtype.val he'⟩,
        fun ⟨x,hx,he'⟩ => ⟨x,hx,Subtype.ext he'⟩⟩
    rw [heq]
    exact hfreq z.val z.property hz
  obtain ⟨w,hw,hp,hq⟩ := complete hc hb' he (open_decomp hc hb' he hι hn hd hfr hrow hcol)
  refine ⟨w,hw,?_,?_⟩
  · intro j x hx y hy heq
    exact hp j hx hy (Subtype.ext heq)
  · intro j
    have hz := congrArg (fun S : Set X => (Subtype.val : X → β) '' S) (hq j)
    simp only [Set.image_image] at hz
    change point '' fiber w j = point '' fiber b j at hz
    rw [hz]
    exact hb j

theorem rare_labelled (M : Matroid β) (B : ι → Set β) (hB : ∀ i, M.IsBase (B i))
    (n δ : ℕ) (hι : Fintype.card ι = n) (hr : M.eRank = n) (hn : 0 < n)
    (hd : 2*10^9*δ ≤ n) (T : Set β)
    (hfreq : ∀ x ∈ ⋃ i, B i, x ∉ T → n ≤ {i | x ∈ B i}.ncard + δ)
    (b : Labels B → ι) (hb : ∀ j, (M.comap point).IsBase (fiber b j))
    (hs : ∀ x : Labels B, point x ∈ T → ∀ y : Labels B, point y ∈ T →
      b x = b y → x.1 = y.1 → x = y)
    (hrow : ∀ i, {x : Labels B | point x ∈ T ∧ x.1 = i}.ncard ≤ δ)
    (hcol : ∀ j, {x : Labels B | point x ∈ T ∧ b x = j}.ncard ≤ δ) :
    Rearrangement M B := by
  refine rare_from_columns M B hB n δ hι hr hn hd T hfreq b
    (fun j => (Matroid.comap_isBase_iff.mp (hb j)).2.1) ?_ hs hrow hcol
  intro j
  apply (Matroid.comap_isBase_iff.mp (hb j)).1.isBase_of_isBase_subset (hB j)
  rw [← row_image B j]
  exact Set.image_mono (fun x _ => (hB x.1).subset_ground x.2.2)

omit [Fintype ι] in
private lemma load_of_rank {M : Matroid β} {B : ι → Set β} {T : Set β} {δ : ℕ}
    (b : Labels B → ι) (hi : ∀ j, InjOn point (fiber b j))
    (hb : ∀ j, M.IsBase (point '' fiber b j)) (ht : M.eRk T ≤ δ) (j : ι) :
    {x : Labels B | point x ∈ T ∧ b x = j}.ncard ≤ δ := by
  let A := {x : Labels B | point x ∈ T ∧ b x = j}
  have ha : A ⊆ fiber b j := fun _ hx => hx.2
  have he := (hb j).indep.subset (image_mono ha)
  have hl := (he.encard_le_eRk_of_subset (show point '' A ⊆ T from
    fun _ ⟨x,hx,e⟩ => e ▸ hx.1)).trans ht
  rw [((hi j).mono ha).encard_image] at hl
  exact ENat.toNat_le_toNat hl (by simp) |>.trans_eq (ENat.toNat_coe δ)

theorem rare_rank (M : Matroid β) (B : ι → Set β) (hB : ∀ i, M.IsBase (B i))
    (n δ : ℕ) (hι : Fintype.card ι = n) (hr : M.eRank = n) (hn : 0 < n)
    (hd : 2*10^9*δ ≤ n) (T : Set β)
    (hfreq : ∀ x ∈ ⋃ i, B i, x ∉ T → n ≤ {i | x ∈ B i}.ncard + δ)
    (ht : M.eRk T ≤ δ) : Rearrangement M B := by
  obtain ⟨b,hs,hi,hb⟩ := partial_rearrangement M B hB
    (by rw [hr]; simp) T δ ht (by omega)
  exact rare_from_columns M B hB n δ hι hr hn hd T hfreq b hi hb
    (fun x hx y hy he hc => hs (b y) ⟨he,hx⟩ ⟨rfl,hy⟩ hc)
    (load_of_rank Sigma.fst (point_inj_row B) (fun i => by rw [row_image]; exact hB i) ht)
    (load_of_rank b hi hb ht)

end Rota
