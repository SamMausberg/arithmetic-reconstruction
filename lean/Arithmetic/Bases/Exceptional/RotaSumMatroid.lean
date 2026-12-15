import Arithmetic.Bases.Exceptional.RotaSumArrange
import Arithmetic.Bases.Exceptional.RotaSumThree
import Arithmetic.Bases.Exchanges.RotaTreeRepeated

/-! Rota's basis conjecture with three exceptional rows. We pass to
the finite set of occurrences, so the ambient ground type can be
infinite and the input bases can overlap without restriction. -/
noncomputable section
namespace Rota
open Set Function Delta Matroid
variable {α β ι : Type*} [Fintype ι] {n k : ℕ}

lemma arranged_packing [Finite α] {N : Matroid α} (hr : (Rank.ofMat N) univ = Nat.card ι)
    (c : α → ι) (hb : ∀ i, N.IsBase (fiber c i))
    (h : (Rank.ofMat N).Arranged (fiber c)) : RainbowPacking N c := by
  obtain ⟨A,ha,hc⟩ := h
  have he (i j : ι) : c (A i j) = i := (ha i).subset ⟨j,rfl⟩
  have hi (i : ι) : Injective (A i) := by
    apply injective_by_size
    rw [ha, (Rank.ofMat N).base_ncard ((Rank.ofMat_base N _).mpr (hb i)),hr]
  apply Girth.Solved.packing
  refine ⟨A,⟨⟨?_,?_⟩,he⟩,fun j => (Rank.ofMat_base N _).mp (hc j)⟩
  · rintro ⟨i,j⟩ ⟨i',j'⟩ h
    change A i j = A i' j' at h
    have hh := (he i j).symm.trans ((congrArg c h).trans (he i' j'))
    subst i'
    rw [hi i h]
  intro x
  have hx : x ∈ range (A (c x)) := by rw [ha]; exact rfl
  obtain ⟨j,hj⟩ := hx
  exact ⟨(c x,j),hj⟩

variable {M : Matroid β} {B : ι → Set β}

omit [Fintype ι] in
lemma covers_labels [Finite (Labels B)] (hB : ∀ i, M.IsBase (B i))
    (s i : ι) (h : ∀ b ∈ B s, ∃ o ∈ B i, b ∈ M.closure {o}) :
    Covers (Rank.ofMat (M.comap point)) (fiber (Sigma.fst : Labels B → ι) s) (fiber Sigma.fst i) := by
  intro b hb
  have he : b.1 = s := hb
  obtain ⟨o,ho,hcl⟩ := h (point b) (by rw [← he]; exact b.2.property)
  let z : Labels B := ⟨i,o,ho⟩
  refine ⟨z,rfl,?_⟩
  let N := M.comap (point (B := B))
  have hs : insert b {z} ⊆ N.closure {z} := by
    refine insert_subset_iff.mpr ⟨?_,?_⟩
    · rw [show N = M.comap point from rfl,comap_closure_eq,mem_preimage,image_singleton]
      exact hcl
    exact N.subset_closure _ (singleton_subset_iff.mpr ((hB i).subset_ground ho))
  have ht : N.eRk (insert b {z}) = N.eRk {z} :=
    le_antisymm ((N.eRk_mono hs).trans_eq (N.eRk_closure_eq _)) (N.eRk_mono (subset_insert _ _))
  exact congrArg ENat.toNat ht

theorem lift_support (hB : ∀ i, M.IsBase (B i)) (hr : M.eRank = n)
    (hi : Fintype.card ι = n) (s : ι) (e : Fin k ↪ ι)
    (ho : ∀ i, i ∉ range e → ∀ b ∈ B s, ∃ o ∈ B i, b ∈ M.closure {o})
    (hs : Finite (Labels B) → Supports (Labels B) k n) : Rearrangement M B := by
  classical
  letI : Nonempty ι := ⟨s⟩
  letI : ∀ i, Fintype (B i) := fun i =>
    (finite_of_encard_eq_coe ((hB i).encard_eq_eRank.trans hr)).fintype
  let N := M.comap (point (B := B))
  have hn : Rank.ofMat N univ = n := by
    change (N.eRk univ).toNat = n
    rw [eRk_univ_eq,lift_rank hB,hr,ENat.toNat_coe]
  have hc : Nat.card ι = n := (Nat.card_eq_fintype_card).trans hi
  have hb (i : ι) := (Rank.ofMat_base N _).mpr (lift_rows hB i)
  apply descend_rows hB
  apply arranged_packing (hn.trans hc.symm) _ (lift_rows hB)
  exact (hs inferInstance).arrange hn hc (hb s) hb e
    (fun i h => covers_labels hB s i (ho i h))

theorem three_exceptional (hB : ∀ i, M.IsBase (B i)) (hr : M.eRank = n)
    (hi : Fintype.card ι = n) (s : ι) (e : Fin 3 ↪ ι)
    (ho : ∀ i, i ∉ range e → ∀ b ∈ B s, ∃ o ∈ B i, b ∈ M.closure {o}) :
    Rearrangement M B := by
  apply lift_support hB hr hi s e ho
  intro h
  have hn := Fintype.card_le_of_injective e e.injective
  rw [Fintype.card_fin,hi] at hn
  exact supports_all hn

theorem repeated_three (hB : ∀ i, M.IsBase (B i)) (hr : M.eRank = n)
    (hi : Fintype.card ι = n) (s : ι) (e : Fin 3 ↪ ι)
    (ho : ∀ i, i ∉ range e → B i = B s) : Rearrangement M B := by
  apply three_exceptional hB hr hi s e
  intro i hi b hb
  refine ⟨b,by rwa [ho i hi],?_⟩
  exact M.mem_closure_of_mem rfl (singleton_subset_iff.mpr ((hB s).subset_ground hb))

end Rota
