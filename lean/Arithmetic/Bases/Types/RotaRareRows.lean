import Arithmetic.Bases.LabelledGirth.RotaLinearRows
import Arithmetic.Bases.Types.RotaRare

/-!
# Rota with a frequently occurring set and unrestricted exceptional points

No bound on rank or on the number of exceptional points is used.
-/
noncomputable section
open scoped Classical
namespace Rota
open Set
variable {β ι : Type*} [Fintype ι]

omit [Fintype ι] in
lemma rare_row_bound {T : Set β} {B : ι → Set β}
    (hf : ∀ i, (B i).Finite) (i : ι) :
    {x : Labels B | point x ∈ T ∧ x.1 = i}.ncard ≤ (B i ∩ T).ncard := by
  refine ncard_le_ncard_of_injOn point ?_ ?_ ((hf i).inter_of_left _)
  · intro x hx
    exact ⟨hx.2 ▸ x.2.2,hx.1⟩
  exact (point_inj_row B i).mono (fun _ hx => hx.2)

theorem rare_rows (M : Matroid β) (B : ι → Set β) (hB : ∀ i, M.IsBase (B i))
    (n δ t : ℕ) (hι : Fintype.card ι = n) (hr : M.eRank = n) (hn : 0 < n)
    (hd : 2*10^9*δ ≤ n) (ht : 2*t+1 ≤ δ ∨ t = 0) (T : Set β)
    (hfreq : ∀ x ∈ ⋃ i, B i, x ∉ T → n ≤ {i | x ∈ B i}.ncard + δ)
    (hrow : ∀ i, (B i ∩ T).ncard ≤ t) :
    Rearrangement M B := by
  have hf (i : ι) : (B i).Finite :=
    Set.finite_of_encard_eq_coe ((hB i).encard_eq_eRank.trans hr)
  letI : ∀ i, Fintype (B i) := fun i => (hf i).fintype
  let U := point (B := B) ⁻¹' T
  have hu (i : ι) : {x ∈ U | x.1 = i}.ncard ≤ t :=
    (rare_row_bound hf i).trans (hrow i)
  have hδ (i : ι) : {x ∈ U | x.1 = i}.ncard ≤ δ := (hu i).trans (by omega)
  rcases ht with ht|rfl
  · obtain ⟨b,hb,hs,hc⟩ := linear_rows (M.comap point) Sigma.fst (lift_rows hB)
      U t hu (by omega)
    exact rare_labelled M B hB n δ hι hr hn hd T hfreq b hb hs hδ
      (fun j => (hc j).trans ht)
  refine rare_labelled M B hB n δ hι hr hn hd T hfreq Sigma.fst (lift_rows hB) ?_ hδ hδ
  intro x hx
  have hm : 0 < {z ∈ U | z.1 = x.1}.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,hx,rfl⟩
  exact (not_lt_of_ge (hu x.1) hm).elim

theorem rare_frequent (M : Matroid β) (B : ι → Set β) (hB : ∀ i, M.IsBase (B i))
    (n t : ℕ) (hι : Fintype.card ι = n) (hr : M.eRank = n) (hn : 0 < n)
    (ht : 6*10^9*t ≤ n) (T : Set β)
    (hfreq : ∀ x ∈ ⋃ i, B i, x ∉ T → n ≤ {i | x ∈ B i}.ncard + t)
    (hrow : ∀ i, (B i ∩ T).ncard ≤ t) :
    Rearrangement M B :=
  rare_rows M B hB n (3*t) t hι hr hn (by omega) (by omega) T
    (fun x hx hT => by have := hfreq x hx hT; omega) hrow

end Rota
