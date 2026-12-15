import Arithmetic.Bases.Packing.RotaCoreMass
import Arithmetic.Bases.Triangles.RotaTriangleEven

/-!
# High girth with concentration around n points

No multiplicity restriction is imposed. Exceptional rows are frozen as
a prefix chosen by the submodular potential. The ordinary rows are
handled by the capacitated marked search and dense triangle decomposition.
-/
noncomputable section
open scoped Classical
namespace Rota.Concentrated
open Set Matroid Girth Regular

variable {α β ι : Type*} [Fintype α] [Fintype ι] [Fintype β]
    {M : Matroid α} {p : α → β} {c : α → ι} {U S : Set β}
    {n d t : ℕ}

omit [Fintype β] in
lemma exceptional_count (p : α → β) (c : α → ι) (U : Set β) (E : Set ι)
    (ht : ∀ i ∈ E, t < (part (p ⁻¹' Uᶜ) c i).ncard)
    (hn : 0 < n) (ht' : t = n / 10^20)
    (hm : 10^50*(cohort p Uᶜ).ncard ≤ 2*n^2) :
    10^30*E.ncard ≤ 2*n := by
  have he : E.ncard * (t+1) ≤ (cohort p Uᶜ).ncard := by
    refine le_trans ?_ (Set.ncard_le_ncard
      (show cohort p Uᶜ ∩ cohort c E ⊆ cohort p Uᶜ from inter_subset_left))
    rw [count_rows]
    have hh : E.ncard*(t+1) = ∑ _i ∈ E.toFinset, (t+1) := by
      rw [Finset.sum_const,smul_eq_mul,Set.ncard_eq_toFinset_card' E]
    rw [hh]
    exact Finset.sum_le_sum fun i hi ↦ ht i (Set.mem_toFinset.mp hi)
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    _ ≤ (10^30*E.ncard)*(10^20*(t+1)) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = 10^50*(E.ncard*(t+1)) := by ring
    _ ≤ 10^50*(cohort p Uᶜ).ncard := Nat.mul_le_mul_left _ he
    _ ≤ 2*n^2 := hm
    _ = _ := by ring

theorem core_labelled [Nonempty ι] (h : Input M c n) (g : Geometry M p n d)
    (hd : 1 ≤ d) (hbig : 10^150*d ≤ n)
    (S : Set β) (hs : S.ncard ≤ n) (hm : 10^120*(cohort p Sᶜ).ncard ≤ n^2) :
    RainbowPacking M c := by
  obtain ⟨U,hu,hl,hf,hv⟩ := many_frequent h g (by omega) hs hm
  let t := n / 10^20
  let E := {i | t < (part (p ⁻¹' Uᶜ) c i).ncard}
  have ht (i : ι) (hi : i ∈ E) : t < (part (p ⁻¹' Uᶜ) c i).ncard := hi
  have he := exceptional_count p c U E ht (by omega) rfl hv
  have hnear : Near p c U E n d t := by
    refine ⟨hd,?_,?_,?_,ht,fun _ hi ↦ le_of_not_gt hi⟩
    · unfold t
      omega
    · unfold t
      omega
    · intro z hz
      have := hf z hz
      unfold t
      omega
  exact near_packing Triangle.even_decomposition h g hnear
    ((Set.ncard_le_ncard hu).trans hs) (by unfold t; omega)

omit [Fintype α] in
lemma label_mass (B : ι → Set β) (S : Set β) :
    (cohort (point (B := B)) Sᶜ).ncard = ∑ i, (B i \ S).ncard := by
  rw [count_all _ Sigma.fst]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let D := part (cohort (point (B := B)) Sᶜ) Sigma.fst i
  have hi : InjOn point D := (point_inj_row B i).mono (fun _ h ↦ h.2)
  have he : point '' D = B i \ S := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(show x.1 = i from hx.2) ▸ x.2.property,hx.1⟩
    · rintro ⟨hz,hn⟩
      exact ⟨⟨i,z,hz⟩,⟨hn,rfl⟩,rfl⟩
  exact (Set.ncard_image_of_injOn hi).symm.trans (congrArg Set.ncard he)

end Rota.Concentrated

namespace Rota.Full
open Set Matroid Girth Concentrated
variable {β ι : Type*} [Fintype ι] [Fintype β]

/-- The concentration case for the high-girth theorem. -/
theorem core (M : Matroid β) (B : ι → Set β) (n d : ℕ)
    (hd : 1 ≤ d) (hbig : 10^150*d ≤ n) (hι : Fintype.card ι = n)
    (hg : M.E = Set.univ) (hr : M.eRank = n) (hB : ∀ i, M.IsBase (B i))
    (_hcov : ∀ p, ∃ i, p ∈ B i) (hhigh : Girth.HighGirth M n d)
    (S : Set β) (hs : S.ncard ≤ n)
    (hcore : 10^120 * (∑ i, (B i \ S).ncard) ≤ n^2) :
    Rearrangement M B := by
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have g := geometry M (point (B := B)) hg hhigh
  have h : Input (M.comap point) (Sigma.fst : Labels B → ι) n :=
    ⟨g.ground,(lift_rank hB).trans hr,hι,lift_rows hB⟩
  exact descend_rows hB (core_labelled h g hd hbig S hs (by rwa [label_mass]))

end Rota.Full
