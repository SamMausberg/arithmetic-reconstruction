import Arithmetic.Bases.Paving.DeltaPaveTest

/-! A placement passing all the tests satisfies every Hall inequality. -/
noncomputable section
open scoped Classical
open Set Function
namespace Rota.Delta.Pave

lemma two_members {τ : Type*} [Fintype τ] {S : Set τ} (h : 2 ≤ S.ncard) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b := by
  by_contra! hn
  have hh := (ncard_le_one_iff (Set.toFinite S)).mpr (fun ha hb ↦ hn _ ha _ hb)
  omega

variable {α ι : Type*} [Fintype α] [Fintype ι] {n : ℕ}
    {R : Rank α} {B : ι → Set α} {A : ι → Fin n → α}
    {F G S : Set α} {i : ι} {j l : Fin n}
variable {a b : Fin n}

lemma Input.obstruction (X : Input R B n) (hA : Proper B A)
    (hinj : Injective (hyper R A)) (hbad : ¬ Ready R A) :
    ∃ (J : Set (Fin n)) (S : Set α), 3 ≤ J.ncard ∧ S.Nonempty ∧
      (∀ j ∈ J, S ⊆ hyper R A j) ∧ n < S.ncard + J.ncard := by
  unfold Ready at hbad
  push_neg at hbad
  obtain ⟨J,S,hJ,hb⟩ := hbad
  have hs := R.cap S
  have hm := (R.max S).trans_eq X.rank
  have hc : J.ncard ≤ n := (ncard_le_ncard (subset_univ J)).trans_eq (by
    rw [ncard_univ,Nat.card_fin])
  have ht : S.Nonempty := nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨a,ha⟩ := nonempty_of_ncard_ne_zero (by omega : J.ncard ≠ 0)
  have hr := (X.wall hA a).2
  have := R.mono (hJ a ha)
  obtain ⟨b,hbj,c,hcj,hbc⟩ := two_members (by omega : 2 ≤ J.ncard)
  have h₀ := ncard_le_ncard (subset_inter (hJ b hbj) (hJ c hcj))
  have h₁ := X.inter (X.wall hA b) (X.wall hA c) (hinj.ne hbc)
  exact ⟨J,S,by omega,ht,hJ,by omega⟩

namespace Seed
variable [Nonempty α] (D : Seed R B n) (X : Input R B n) (Z : Light B n)
    (hA : A ∈ D.space) (hs : ∀ c : Code n, ¬ test R B c A)
include X Z hA hs

lemma distinct : Injective (hyper R A) := by
  intro a j he
  by_contra hn
  have hm : Small B n (hyper R A a) := by
    by_contra hb
    exact hn ((ncard_le_one_iff (Set.toFinite _)).mp (D.control A hA.1 hA.2)
      (show a ∈ {l | ¬ Small B n (hyper R A l)} from hb)
      (show j ∈ {l | ¬ Small B n (hyper R A l)} from show ¬ Small B n (hyper R A j) by rw [← he]; exact hb))
  apply hs (.inl (a,j))
  refine ⟨fun h ↦ hn (Eq.symm h),?_⟩
  rw [trimmed,if_pos hm,he,inter_eq_left.mpr (col_sub _ _ _)]
  have := X.card_col hA.1 j
  have := Z.big
  omega

omit Z in
lemma triple (hj : j ∉ ({a,b} : Set (Fin n))) (hm : Small B n (hyper R A j)) :
    2 * (hyper R A j ∩ common R A a b).ncard ≤ n := by
  let K := common R A a b
  let U := hyper R A j ∩ K
  let T := column A j
  have hh : (T ∩ K).ncard < 2*(n/10) :=
    lt_of_not_ge fun he ↦ hs (.inr (.inl (a,b,j))) ⟨hj,he⟩
  have hu : (U \ T).ncard < 2*(n/10) := by
    by_contra! h₀
    let f := label K n
    have ht : U \ T ⊆ range f := (diff_subset.trans inter_subset_right).trans
      (subset_label (X.common_card hA.1 a b))
    apply hs (.inr (.inr (.inl (a,b,j,f ⁻¹' (U \ T)))))
    refine ⟨hj,?_⟩
    change Near R B A j (f '' (f ⁻¹' (U \ T)))
    rw [image_preimage_eq_of_subset ht]
    exact ⟨h₀,hm,fun _ h ↦ ⟨h.1.1,h.2⟩⟩
  have hw : U ⊆ (U \ T) ∪ (T ∩ K) := by
    intro x hx
    by_cases xt : x ∈ T
    · exact .inr ⟨xt,hx.2⟩
    exact .inl ⟨hx,xt⟩
  have := (ncard_le_ncard hw).trans (ncard_union_le _ _)
  change 2 * U.ncard ≤ n
  omega

lemma ready : Ready R A := by
  by_contra h
  have hi := D.distinct X Z hA hs
  obtain ⟨J,S,ht,hS,hJ,hf⟩ := X.obstruction hA.1 hi h
  let W := {j | ¬ Small B n (hyper R A j)}
  have hw : W.ncard ≤ 1 := D.control _ hA.1 hA.2
  obtain ⟨j,hj,hj'⟩ := exists_mem_notMem_of_ncard_lt_ncard (by omega : W.ncard < J.ncard)
  have hm : Small B n (hyper R A j) := by_contra fun h ↦ hj' h
  have := ncard_diff_singleton_add_one hj
  obtain ⟨a,ha,b,hb,hab⟩ := two_members (by omega : 2 ≤ (J \ {j}).ncard)
  have hP : j ∉ ({a,b} : Set (Fin n)) := by
    rintro (rfl|h')
    · exact ha.2 rfl
    exact hb.2 (Eq.symm h')
  have hk : S ⊆ common R A a b := by
    rw [common,if_neg (hi.ne hab)]
    exact subset_inter (hJ a ha.1) (hJ b hb.1)
  have hl : 2 * S.ncard ≤ n := (Nat.mul_le_mul_left 2
    (ncard_le_ncard (subset_inter (hJ j hj) hk))).trans (D.triple X hA hs hP hm)
  obtain ⟨x,hx⟩ := hS
  obtain ⟨l,rfl⟩ := subset_label (X.common_card hA.1 a b) (hk hx)
  let x := label (common R A a b) n l
  let E := eligible R B A {a,b} x
  let T := {j | x ∈ column A j}
  have hx' : x ∈ S := hx
  have he : E.ncard < 3*(n/10) :=
    lt_of_not_ge fun h ↦ hs (.inr (.inr (.inr (a,b,l)))) h
  have hv : T.ncard ≤ n/10^26 := Z.frequency hA.1 x
  have hz : J ⊆ E ∪ T ∪ W ∪ {a,b} := by
    intro k hkj
    by_cases hp : k ∈ ({a,b} : Set (Fin n))
    · exact .inr hp
    by_cases hw' : k ∈ W
    · exact .inl (.inr hw')
    by_cases ht' : k ∈ T
    · exact .inl (.inl (.inr ht'))
    exact .inl (.inl (.inl ⟨hp,by_contra fun h ↦ hw' h,hJ k hkj hx',ht'⟩))
  have := ncard_le_ncard hz
  have := ncard_union_le E T
  have := ncard_union_le (E ∪ T) W
  have := ncard_union_le (E ∪ T ∪ W) ({a,b} : Set (Fin n))
  have := pair_card a b
  have := Z.big
  omega

end Seed

theorem Input.ready (X : Input R B n) (Z : Light B n) : ∃ A : ι → Fin n → α, Proper B A ∧ Ready R A := by
  obtain ⟨D⟩ := X.seed Z
  letI : Nonempty α := (nonempty_of_ncard_ne_zero (show (univ : Set α).ncard ≠ 0 by
    have := R.cap univ
    have := X.rank
    have := X.pos
    omega)).to_subtype.map Subtype.val
  obtain ⟨A,hA,hs⟩ := D.safe X Z
  exact ⟨A,hA.1,D.ready X Z hA hs⟩

end Rota.Delta.Pave
