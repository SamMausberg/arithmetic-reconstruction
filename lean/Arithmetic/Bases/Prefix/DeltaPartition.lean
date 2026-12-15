import Arithmetic.Bases.Prefix.DeltaSingle
import Arithmetic.Bases.Binary.RotaBinaryPartition

/-! Partition exchange for splitting the cycles. The two-part form
    follows directly from the matroid partition theorem. -/
noncomputable section
open Set Function
namespace Rota.Delta.Rank

variable {α : Type*} {R Q : Rank α} {X B U V : Set α}

/-- Convert to finite-set ranks for the polymatroid partition lemma. -/
def poly [DecidableEq α] (R : Rank α) : Rota.Binary.Rank α where
  val A := R (A : Set α)
  empty := by simp
  mono h := R.mono (Finset.coe_subset.mpr h)
  sub A B := by
    rw [Finset.coe_inter,Finset.coe_union]
    exact R.sub _ _

variable [Finite α]

lemma partition_two (h : ∀ S ⊆ X, S.ncard ≤ R S + Q S) :
    ∃ P T : Set α, P ∪ T = X ∧ Disjoint P T ∧ R P = P.ncard ∧ Q T = T.ncard := by
  classical
  let I := (Set.toFinite X).toFinset
  have he : (I : Set α) = X := Set.Finite.coe_toFinset _
  have hc : ∀ J ⊆ I, J.card ≤ R.poly J + Q.poly J := by
    intro J hJ
    rw [← ncard_coe_finset J]
    exact h _ ((Finset.coe_subset.mpr hJ).trans he.subset)
  obtain ⟨f,hf,hg⟩ := Rota.Binary.Rank.partition_two hc
  let cell (b : Bool) := (Rota.Binary.Rank.cell I f b : Set α)
  have hm (b : Bool) (a : α) : a ∈ cell b ↔ a ∈ I ∧ f a = b := Rota.Binary.Rank.mem_cell
  refine ⟨cell true,cell false,?_,?_,(R.cap _).antisymm ?_,(Q.cap _).antisymm ?_⟩
  · rw [← he]
    ext a
    rw [mem_union,hm,hm]
    cases f a <;> simp
  · apply disjoint_left.mpr
    intro a ha hb
    exact Bool.noConfusion (((hm _ _).mp ha).2.symm.trans ((hm _ _).mp hb).2)
  · rw [show (cell true).ncard = _ from ncard_coe_finset _]
    exact hf.le
  · rw [show (cell false).ncard = _ from ncard_coe_finset _]
    exact hg.le

lemma Base.complement (hB : R.Base B) (hu : U ∪ V = B) (hd : Disjoint U V) :
    (R.over V).Base U := by
  have hv : V ⊆ B := subset_union_right.trans hu.subset
  have hr := R.over_univ V
  have hr' := R.over_add V U
  rw [union_comm,hu,hB.1] at hr'
  have hc := ncard_union_eq hd
  rw [hu,R.base_ncard hB] at hc
  have hv' := R.subrank hB.2 hv
  exact ⟨by omega,by omega⟩

/-- Partition the second basis to give a basis in each of the two
    complementary contractions of the first. -/
theorem partition_exchange (hB : R.Base B) (hX : R.Base X)
    (hu : U ∪ V = B) (hd : Disjoint U V) :
    ∃ P T : Set α, P ∪ T = X ∧ Disjoint P T ∧
      (R.over V).Base P ∧ (R.over U).Base T := by
  have hc : U.ncard + V.ncard = R univ :=
    (ncard_union_eq hd).symm.trans (hu ▸ R.base_ncard hB)
  have hU := hB.complement hu hd
  have hV := hB.complement ((union_comm V U).trans hu) hd.symm
  have hrU := (R.over V).base_ncard hU
  have hrV := (R.over U).base_ncard hV
  have hcap : ∀ S ⊆ X, S.ncard ≤ R.over V S + R.over U S := by
    intro S hs
    have hi := R.subrank hX.2 hs
    have hm := R.mono (show S ⊆ (U ∪ S) ∩ (V ∪ S) from
      subset_inter subset_union_right subset_union_right)
    have hm' := R.mono (show B ⊆ (U ∪ S) ∪ (V ∪ S) from hu.symm.subset.trans
      (union_subset_union subset_union_left subset_union_left))
    have h₁ := R.sub (U ∪ S) (V ∪ S)
    have h₂ := R.over_add V S
    have h₃ := R.over_add U S
    have h₄ := R.over_univ V
    have h₅ := R.over_univ U
    have h₆ := hB.1
    omega
  obtain ⟨P,T,hpt,hdis,hrp,hrt⟩ := partition_two hcap
  have h₁ := ncard_union_eq hdis
  rw [hpt,R.base_ncard hX] at h₁
  have h₂ := (R.over V).max P
  have h₃ := (R.over U).max T
  exact ⟨P,T,hpt,hdis,⟨by omega,hrp⟩,⟨by omega,hrt⟩⟩

end Rota.Delta.Rank
