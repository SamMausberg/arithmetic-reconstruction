import Arithmetic.Bases.Prefix.DeltaGraph

/-! Rank inequalities forced by incompatible pairs of complements. -/
noncomputable section
open Set
namespace Rota.Delta.Rank
variable {α : Type*} (R : Rank α) {A B C D E S T U V W Z : Set α} {x y : α}

/-- Chain rule for relative ranks. -/
lemma chain (S A B : Set α) :
    R.over S A + R.over (S ∪ A) B = R.over S (A ∪ B) := by
  have h₁ := R.over_add S A
  have h₂ := R.over_add (S ∪ A) B
  rw [union_assoc] at h₂
  have h₃ := R.over_add S (A ∪ B)
  omega

lemma chain_swap (S A B : Set α) :
    R.over S A + R.over (S ∪ A) B = R.over S B + R.over (S ∪ B) A := by
  rw [R.chain, R.chain, union_comm A B]

lemma rank_replace (h : A ⊆ B) (h' : R A = R B) (C : Set α) :
    R (C ∪ A) = R (C ∪ B) := by
  rw [union_comm C A, union_comm C B]
  exact R.extend_eq h h' C

lemma pair_of_rank_one (ha : R A = 1) (hb : R B = 1) (hab : R (A ∪ B) = 2)
    (hx : x ∈ A) (hy : y ∈ B) (hx' : x ∈ R.live) (hy' : y ∈ R.live) :
    R {x,y} = 2 := by
  have h₁ := R.extend_eq (singleton_subset_iff.mpr hx) (show R {x} = R A by
    rw [ha]; exact hx') ({y} : Set α)
  have h₂ := R.rank_replace (singleton_subset_iff.mpr hy) (show R {y} = R B by
    rw [hb]; exact hy') A
  rw [singleton_union] at h₁
  exact h₁.trans (h₂.trans hab)

lemma cross_partner [Finite α] (ha : R A = 1) (hab : R (A ∪ B) = 2)
    (hx : x ∈ A) (hx' : x ∈ R.live) : ∃ y ∈ B, R {x,y} = 2 := by
  have h₁ := R.extend_eq (singleton_subset_iff.mpr hx) (show R {x} = R A by
    rw [ha]; exact hx') B
  by_contra! h
  have hh : B ⊆ R.cl {x} := by
    intro y hy
    by_contra hm
    exact h y hy (R.ind_pair_iff.mpr ⟨hx',hm⟩)
  have hs : {x} ∪ B ⊆ R.cl {x} := union_subset (R.subset_cl _) hh
  have h' := R.mono hs
  change R {x} = 1 at hx'
  have hc : R (R.cl {x}) = 1 := (R.cl_rank _).trans hx'
  omega

/-- A rank-two pair seen as one common direction over T and as
    distinct nonloop directions over V. -/
structure Fork (R : Rank α) (U T V W Z : Set α) : Prop where
  t : R.Comp U T
  v : R.Comp U V
  lowW : R.over W U = 1
  lowZ : R.over Z U = 1
  together : R.over T (W ∪ Z) = 1
  separate : R.over V (W ∪ Z) = 2
  vW : R.over V W = 1
  vZ : R.over V Z = 1

namespace Fork
variable {R : Rank α}

lemma swap (h : R.Fork U T V W Z) : R.Fork U T V Z W where
  t := h.t
  v := h.v
  lowW := h.lowZ
  lowZ := h.lowW
  together := by rw [union_comm]; exact h.together
  separate := by rw [union_comm]; exact h.separate
  vW := h.vZ
  vZ := h.vW

variable [Finite α]

lemma still_low (h : R.Fork U T V W Z) (hst : S ⊆ R.cl T) :
    1 ≤ R.over (S ∪ (W ∪ Z)) U := by
  have hh := R.over_anti (union_subset_union_left (W ∪ Z) hst) U
  have hc := R.rank_replace (R.subset_cl T) (R.cl_rank T).symm (W ∪ Z)
  rw [union_comm (W ∪ Z) T, union_comm (W ∪ Z) (R.cl T)] at hc
  have hs := R.over_add (R.cl T ∪ (W ∪ Z)) U
  have ha := R.mono (show T ∪ U ⊆ (R.cl T ∪ (W ∪ Z)) ∪ U from
    union_subset_union_left U ((R.subset_cl T).trans subset_union_left))
  have h₁ := h.t.join
  have h₂ := h.t.high
  have h₃ := h.together
  have h₄ := R.over_add T (W ∪ Z)
  omega

lemma no_collapse (h : R.Fork U T V W Z) (hst : S ⊆ R.cl T)
    (hp : A ⊆ W) (hsep : 0 < R.over (S ∪ Z) A) :
    0 < R.over (S ∪ U) A := by
  have h₁ := h.still_low hst
  have h₂ := R.over_anti (show (S ∪ Z) ∪ A ⊆ S ∪ (W ∪ Z) by
    exact union_subset (union_subset subset_union_left
      (subset_union_right.trans subset_union_right)) (hp.trans
        (subset_union_left.trans subset_union_right))) U
  have h₃ := R.over_anti (show S ∪ U ⊆ (S ∪ Z) ∪ U from
    union_subset_union_left U subset_union_left) A
  have h₄ := R.over_anti (show Z ⊆ S ∪ Z from subset_union_right) U
  have h₅ := R.chain_swap (S ∪ Z) A U
  have h₆ := h.lowZ
  omega

lemma rank_mod_common (h : R.Fork U T V W Z)
    (hst : S ⊆ R.cl T) (hsv : S ⊆ R.cl V) : 2 ≤ R.over S W := by
  have hsep : 0 < R.over (S ∪ Z) W := by
    have hh := R.over_anti (union_subset_union_left Z hsv) W
    have he : R.over (R.cl V) = R.over V :=
      R.over_eq_of_cl (fun _ hx ↦ R.subset_cl _ (R.subset_cl _ hx)) (Subset.refl _)
    have h₁ := R.chain (R.cl V) Z W
    rw [he, union_comm Z W, h.separate, h.vZ] at h₁
    omega
  have h₁ := h.no_collapse hst (Subset.refl _) hsep
  have h₂ := R.chain_swap S W U
  have h₃ := R.over_anti (show W ⊆ S ∪ W from subset_union_right) U
  have h₄ := h.lowW
  have h₅ := h.t.rel_of_subcl hst
  omega

lemma rank_two (h : R.Fork U T V W Z) : 2 ≤ R W := by
  exact le_trans (h.rank_mod_common (empty_subset _) (empty_subset _)) (R.over_le _ _)

/-- A point of W cannot lie in the closure of U. -/
lemma quotient_live (h : R.Fork U T V W Z) (hx : x ∈ W) (hx' : x ∈ R.live) :
    x ∈ (R.over U).live := by
  by_contra hn
  have hsub : {x} ⊆ R.cl U := by
    rw [singleton_subset_iff, R.mem_cl_iff]
    have hh := (R.over U).singleton x
    change ¬ R.over U {x} = 1 at hn
    omega
  have gx : R.over V {x} = 1 := by
    have h₁ := (R.over V).singleton x
    have h₂ := R.chain V {x} U
    have h₃ := R.chain V U {x}
    have h₄ := h.v.rel
    have h₅ : R.over (V ∪ U) {x} = 0 := R.over_zero_iff.mpr
      (hsub.trans (R.cl_mono subset_union_right))
    have h₆ := R.over_add {x} U
    have h₇ := (R.cl_sub_iff U {x}).mp hsub
    rw [union_comm] at h₆
    have h₈ := R.over_anti (show {x} ⊆ V ∪ {x} from subset_union_right) U
    have h₉ := h.v.low
    change R {x} = 1 at hx'
    rw [union_comm {x} U] at h₂
    omega
  have gsep : 0 < R.over Z {x} := by
    have h₁ := (R.over V).extend_eq (singleton_subset_iff.mpr hx)
      (gx.trans h.vW.symm) Z
    have h₂ := R.chain V Z {x}
    have h₃ := R.over_anti (show Z ⊆ V ∪ Z from subset_union_right) {x}
    rw [union_comm {x} Z, h.separate] at h₁
    rw [h.vZ] at h₂
    omega
  have hg := h.no_collapse (S := ∅) (empty_subset _) (singleton_subset_iff.mpr hx)
    (by simpa only [empty_union] using gsep)
  rw [empty_union, R.over_zero_iff.mpr hsub] at hg
  omega

lemma joint_rank (h : R.Fork U T V W Z) (hw : R W = 2) (hz : R Z = 2) :
    R.over U (W ∪ Z) = 2 := by
  have hh : 3 ≤ R (W ∪ Z) := by
    have h₁ := R.over_anti (show W ⊆ V ∪ W from subset_union_right) Z
    have h₂ := R.over_add W Z
    have h₃ := R.chain V W Z
    rw [h.vW,h.separate] at h₃
    omega
  have h₁ := R.over_add (W ∪ Z) U
  have h₂ := R.over_add U (W ∪ Z)
  rw [union_comm (W ∪ Z) U] at h₁
  have h₃ := h.still_low (empty_subset _)
  rw [empty_union] at h₃
  have h₄ := h.t.low
  have h₅ := R.over_add U W
  have h₆ := R.over_add U Z
  have h₇ := R.over_add W U
  have h₈ := R.over_add Z U
  rw [union_comm, h.lowW] at h₇
  rw [union_comm, h.lowZ] at h₈
  have h₉ := (R.over U).union_le W Z
  omega

omit [Finite α] in
lemma quotient_dir (h : R.Fork U T V W Z) (hw : R W = 2) :
    R.over U W = 1 := by
  have h₁ := R.over_add U W
  have h₂ := R.over_add W U
  rw [h.lowW,union_comm] at h₂
  have h₃ := h.t.low
  omega

lemma quotient_pair (h : R.Fork U T V W Z)
    (hw : R W = W.ncard) (hz : R Z = Z.ncard)
    (cw : W.ncard = 2) (cz : Z.ncard = 2) (hx : x ∈ W) (hy : y ∈ Z) :
    R.over U {x,y} = 2 := by
  have hlx : x ∈ R.live := by
    simpa using R.subrank hw (singleton_subset_iff.mpr hx)
  have hly : y ∈ R.live := by
    simpa using R.subrank hz (singleton_subset_iff.mpr hy)
  have hwr := hw.trans cw
  have hzr := hz.trans cz
  exact (R.over U).pair_of_rank_one (h.quotient_dir hwr) (h.swap.quotient_dir hzr)
    (h.joint_rank hwr hzr) hx hy (h.quotient_live hx hlx) (h.swap.quotient_live hy hly)

end Fork
end Rota.Delta.Rank
