import Arithmetic.Bases.Paving.DeltaPaveTurn
import Arithmetic.Bases.Paving.DeltaPavePad

/-! Protect the placement against all hyperplanes of large weight. -/
noncomputable section
open scoped Classical
open Set Function
namespace Rota.Delta.Pave

def Marked {α ι : Type*} {n : ℕ} (L : Set (ι × Fin n)) (A : ι → Fin n → α)
    (F : Set α) (j : Fin n) : Prop := ∃ i, (i,j) ∈ L ∧ A i j ∉ F

structure Seed {α ι : Type*} [Fintype ι] (R : Rank α) (B : ι → Set α) (n : ℕ) where
  initial : ι → Fin n → α
  L : Set (ι × Fin n)
  init : Proper B initial
  thin : Thin L
  control : ∀ A, Proper B A → Same L initial A →
    {j | ¬ Small B n (hyper R A j)}.ncard ≤ 1

variable {α ι : Type*} [Fintype α] [Fintype ι] {n : ℕ}
    {R : Rank α} {B : ι → Set α} {A : ι → Fin n → α}
    {F G S : Set α} {i : ι} {j l : Fin n}
variable {L K : Set (ι × Fin n)} {A' : ι → Fin n → α}

omit [Fintype α] [Fintype ι] in
lemma Same.trans (h : Same L A A') (hk : L ⊆ K) {A'' : ι → Fin n → α}
    (h' : Same K A' A'') : Same L A A'' :=
  fun i j hL ↦ (h i j hL).trans (h' i j (hk hL))

omit [Fintype α] [Fintype ι] in
lemma Marked.keep (h : Marked L A F j) (hk : L ⊆ K) (he : Same L A A') :
    Marked K A' F j := by
  obtain ⟨i,hi,hh⟩ := h
  exact ⟨i,hk hi,by rw [← he _ _ hi]; exact hh⟩

omit [Fintype α] [Fintype ι] in
lemma Marked.avoids (h : Marked L A F j) (he : Same L A A') :
    ¬ column A' j ⊆ F := by
  obtain ⟨i,hi,hh⟩ := h
  intro hs
  exact hh (he i j hi ▸ hs (column_mem A' i j))

section Numeric
omit [Fintype α] [Fintype ι] in
private lemma locked_arith (Z : Light B n) {r a b : ℕ}
    (hr : r+1 = n) (ha : 2*a ≤ n^2 + n*(n/10^26))
    (hb : b ≤ n * (2*10^12))
    (hh : r * (3*n) ≤ 4 * (2*10^12*n + b + a)) : False := by
  have h₀ := Z.big
  have h₁ : r*(3*n) + 3*n = 3*n^2 := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,hr]; ring
  have h₂ : (10^26) * (n*(n/10^26)) ≤ n^2 := by
    rw [mul_left_comm,pow_two]
    exact Nat.mul_le_mul_left _ (by omega)
  have h₃ : 10^26*n ≤ n^2 := (Nat.mul_le_mul_right n h₀).trans_eq (pow_two n).symm
  omega
end Numeric

omit [Fintype α] in
lemma Input.row_free (X : Input R B n) (Z : Light B n) (hL : Thin L)
    (hF : 2 * weight B F ≤ n^2 + n*(n/10^26)) (j : Fin n) :
    ∃ i, (i,j) ∉ L ∧ 4*((colsLocked L i).ncard + (B i ∩ F).ncard) ≤ 3*n := by
  let f (i : ι) := (if i ∈ rowsLocked L j then n else 0) +
    (colsLocked L i).ncard + (B i ∩ F).ncard
  have he : ∑ i, f i = (rowsLocked L j).ncard * n + L.ncard + weight B F := by
    unfold f
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,count_ite,count_prod L]
    rfl
  by_contra! h
  have ha (i : ι) : 3*n ≤ 4*f i := by
    unfold f
    by_cases hi : i ∈ rowsLocked L j
    · rw [if_pos hi]; omega
    rw [if_neg hi,zero_add]
    exact (h i hi).le
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ ha i)
  rw [Finset.sum_const,smul_eq_mul,Finset.card_univ,← Finset.mul_sum,he] at hh
  exact locked_arith Z X.rows hF hL.total
    (hh.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hL j)) _) _)))

omit [Fintype α] in
lemma Input.outsider (X : Input R B n) (Z : Light B n) (hL : Thin L) (P : Proper B A)
    (hF : 2 * weight B F ≤ n^2 + n*(n/10^26)) (j : Fin n) :
    ∃ A' : ι → Fin n → α, Proper B A' ∧ Same L A A' ∧ ∃ i, A' i j ∉ F := by
  by_cases hh : ∃ i, A i j ∉ F
  · exact ⟨A,P,fun _ _ _ ↦ rfl,hh⟩
  push_neg at hh
  obtain ⟨i,hi,ht⟩ := X.row_free Z hL hF j
  let U := colsLocked L i ∪ {k | A i k ∈ F}
  let V := {k | A i j ∈ column A k}
  have hu : U.ncard ≤ (colsLocked L i).ncard + (B i ∩ F).ncard := by
    rw [← P.row_card]
    exact ncard_union_le _ _
  have hv : V.ncard ≤ n/10^26 := Z.frequency P _
  have hw : (U ∪ V).ncard < (univ : Set (Fin n)).ncard := by
    rw [ncard_univ,Nat.card_fin]
    have := ncard_union_le U V
    have := Z.big
    omega
  obtain ⟨l,_,hl⟩ := exists_mem_notMem_of_ncard_lt_ncard hw
  have hg : A i l ∉ F := fun h ↦ hl (.inl (.inr h))
  have hs : Valid L A j (i,l) := by
    refine ⟨hi,fun h ↦ hl (.inl (.inl h)),fun h ↦ hl (.inr h),?_⟩
    rintro ⟨p,he⟩
    exact hg (he ▸ hh p)
  exact ⟨_,hs.proper P,hs.same,i,by rw [turn_src]; exact hg⟩

omit [Fintype α] in
lemma Input.lock_wall (X : Input R B n) (Z : Light B n) (P : Proper B A)
    (hL : ∀ j, (rowsLocked L j).ncard < 2*10^12)
    (hF : 2 * weight B F ≤ n^2 + n*(n/10^26)) (T : Set (Fin n)) :
    ∃ (A' : ι → Fin n → α) (K : Set (ι × Fin n)), Proper B A' ∧ L ⊆ K ∧ Same L A A' ∧
      (∀ j, (rowsLocked K j).ncard ≤ (rowsLocked L j).ncard + if j ∈ T then 1 else 0) ∧
      ∀ j ∈ T, Marked K A' F j := by
  induction T, Set.toFinite T using Set.Finite.induction_on with
  | empty => exact ⟨A,L,P,Subset.rfl,fun _ _ _ ↦ rfl,fun _ ↦ by simp,by simp⟩
  | @insert j T hj _ ih =>
    obtain ⟨A',K,hP,hK,hA,hb,hm⟩ := ih
    have ht : Thin K := by
      intro k
      have := hL k
      have := hb k
      split at this <;> omega
    obtain ⟨A'',hP',hs,i,hi⟩ := X.outsider Z ht hP hF j
    refine ⟨A'',insert (i,j) K,hP',hK.trans (subset_insert _ _),hA.trans hK hs,?_,?_⟩
    · intro k
      by_cases hk : k = j
      · subst k
        have he : rowsLocked (insert (i,j) K) j = insert i (rowsLocked K j) := by
          ext; simp [rowsLocked]
        rw [he,if_pos (mem_insert _ _)]
        exact (ncard_insert_le _ _).trans (Nat.add_le_add_right (by simpa [hj] using hb j) _)
      have he : rowsLocked (insert (i,j) K) k = rowsLocked K k := by
        ext; simp [rowsLocked,hk]
      simpa only [he,mem_insert_iff,hk,false_or] using hb k
    intro k hk
    rcases hk with rfl|hk
    · exact ⟨i,mem_insert _ _,hi⟩
    exact (hm k hk).keep (subset_insert _ _) hs


omit [Fintype α] in
lemma Input.lock_all (X : Input R B n) (Z : Light B n) (P : Proper B A)
    (hL : ∀ j, (rowsLocked L j).ncard ≤ 1) (U : Set (Set α))
    (hc : U.ncard < 2*10^12) (hu : U.Finite)
    (hF : ∀ F ∈ U, 2 * weight B F ≤ n^2 + n*(n/10^26)) :
    ∃ (A' : ι → Fin n → α) (K : Set (ι × Fin n)), Proper B A' ∧ L ⊆ K ∧ Same L A A' ∧
      (∀ j, (rowsLocked K j).ncard ≤ U.ncard+1) ∧
      ∀ F ∈ U, ∀ j, Marked K A' F j := by
  induction U, hu using Set.Finite.induction_on with
  | empty =>
    exact ⟨A,L,P,Subset.rfl,fun _ _ _ ↦ rfl,by simpa using hL,by simp⟩
  | @insert F U hf hu ih =>
    rw [ncard_insert_of_notMem hf hu] at hc ⊢
    obtain ⟨A',K,hP,hK,hA,hb,hm⟩ := ih (by omega) (fun G hg ↦ hF G (mem_insert_of_mem _ hg))
    obtain ⟨A'',K',hP',hk,hs,hb',hm'⟩ := X.lock_wall Z hP (fun j ↦ (hb j).trans_lt hc)
      (hF F (mem_insert _ _)) univ
    refine ⟨A'',K',hP',hK.trans hk,hA.trans hK hs,?_,?_⟩
    · intro j
      exact (hb' j).trans (Nat.add_le_add (hb j) (by simp))
    rintro G (rfl|hg) j
    · exact hm' _ (mem_univ j)
    exact (hm G hg j).keep hk hs

lemma Input.seed (X : Input R B n) (Z : Light B n) : Nonempty (Seed R B n) := by
  have hi : 0 < Fintype.card ι := by have := X.rows; have := Z.big; omega
  letI : Nonempty ι := Fintype.card_pos_iff.mp hi
  have hne : {G | Wall R n G}.Nonempty := by
    let i := Classical.arbitrary ι
    obtain ⟨T,_,ht⟩ := exists_subset_card_eq (show n-1 ≤ (B i).ncard by rw [X.size]; omega)
    have hn := X.pos
    exact ⟨R.cl T,R.cl_closed T,by rw [R.cl_rank,X.paving _ (by omega)]; omega⟩
  obtain ⟨G,hg,hmax⟩ := Set.Finite.exists_maximalFor (weight B)
    {G | Wall R n G} (Set.toFinite _) hne
  let U := {F | Wall R n F ∧ ¬ Small B n F} \ {G}
  have hu : U.ncard < 2*10^12 := (ncard_le_ncard diff_subset).trans_lt (X.heavy_card Z)
  have hv (F : Set α) (hf : F ∈ U) : 2 * weight B F ≤ n^2 + n*(n/10^26) := by
    refine X.second Z hf.1.1 hg hf.2 ?_
    exact le_of_not_gt fun h ↦ h.not_ge (hmax hf.1.1 h.le)
  obtain ⟨A,hA,hc⟩ := X.padded G (X.not_sub hg)
  have hout (j : Fin n) (h : ¬ column A j ⊆ G) : ∃ i, A i j ∉ G := by
    obtain ⟨_,⟨i,rfl⟩,hx⟩ := not_subset.mp h
    exact ⟨i,hx⟩
  choose! r hr using hout
  let L : Set (ι × Fin n) := {v | v.1 = r v.2}
  have ht (j : Fin n) : (rowsLocked L j).ncard ≤ 1 :=
    (ncard_le_one_iff (Set.toFinite _)).mpr fun ha hb ↦
      (show _ = r j from ha).trans (show _ = r j from hb).symm
  obtain ⟨A',K,hP,hK,hs,hb,hm⟩ := X.lock_all Z hA ht U hu (Set.toFinite _) hv
  refine ⟨⟨A',K,hP,fun j ↦ (hb j).trans hu,?_⟩⟩
  intro A'' hp he
  refine (ncard_le_ncard (t:={j | column A j ⊆ G}) ?_).trans hc
  intro j hj
  have wh := X.wall hp j
  have hg' : hyper R A'' j = G := by
    by_contra hn
    exact (hm (hyper R A'' j) ⟨⟨wh,hj⟩,hn⟩ j).avoids he (col_sub _ _ _)
  by_contra hh
  have hf := hr j hh
  have ha : A'' (r j) j ∈ G := hg' ▸ col_sub R A'' j (column_mem A'' (r j) j)
  rw [← hs.trans hK he (r j) j rfl] at ha
  exact hf ha

end Rota.Delta.Pave
