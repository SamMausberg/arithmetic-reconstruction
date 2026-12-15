import Arithmetic.Bases.Paving.DeltaPaveOptions

/-! The third counting test. A marked point recovers the original column hyperplane. -/
noncomputable section
open scoped Classical
open Set Function
namespace Rota.Delta.Pave

variable {α ι : Type*} {n : ℕ} {R : Rank α} {B : ι → Set α} {A : ι → Fin n → α}
    {F : Set α} {P : Set (Fin n)} {v : ι × Fin n} {j l : Fin n} {x : α}

def shallow (B : ι → Set α) (n : ℕ) (F : Set α) :=
  {i | 10^10 * (B i ∩ F).ncard ≤ n}

def predict (R : Rank α) (A : ι → Fin n → α) (j : Fin n) (i : ι) (x : α) :=
  R.cl (insert x ((fun r ↦ A r j) '' (univ \ {i})))

def receipt (R : Rank α) (B : ι → Set α) (A : ι → Fin n → α) (x : α) :=
  {u : Fin n × ι × Fin n | u.2.1 ∈ shallow B n (predict R A u.1 u.2.1 x) ∧
    A u.2.1 u.2.2 ∈ predict R A u.1 u.2.1 x}

variable [Fintype ι]

def eligible (R : Rank α) (B : ι → Set α) (A : ι → Fin n → α) (P : Set (Fin n)) (x : α) :=
  {j | j ∉ P ∧ Small B n (hyper R A j) ∧ x ∈ hyper R A j \ column A j}

lemma eligible_loss (R : Rank α) (B : ι → Set α) (A : ι → Fin n → α)
    (P : Set (Fin n)) (x : α) (j : Fin n) (v : ι × Fin n) :
    (eligible R B A P x).ncard ≤ (eligible R B (turn j v A) P x).ncard + 2 := by
  let E := eligible R B (turn j v A) P x
  have hs : eligible R B A P x ⊆ insert j (insert v.2 E) := by
    intro k hk
    by_cases hj : k = j
    · exact .inl hj
    by_cases hv : k = v.2
    · exact .inr (.inl hv)
    refine .inr (.inr ?_)
    simpa only [E,eligible,mem_setOf_eq,hyper,turn_col A hj hv] using hk
  exact (ncard_le_ncard hs).trans ((ncard_insert_le _ _).trans
    (Nat.add_le_add_right (ncard_insert_le _ _) _))

lemma Input.shallow_card (X : Input R B n) (Z : Light B n) (hf : Small B n F) :
    n ≤ 2 * (shallow B n F).ncard := by
  let I := shallow B n F
  have hb : (univ \ I).ncard * n ≤ ∑ i, 10^10 * (B i ∩ F).ncard := by
    exact many fun i hi ↦ (lt_of_not_ge hi.2).le
  rw [← Finset.mul_sum] at hb
  change (univ \ I).ncard * n ≤ 10^10 * weight B F at hb
  have hh : 100 * (univ \ I).ncard ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ X.pos
    rw [mul_assoc,← pow_two]
    exact (Nat.mul_le_mul_left _ hb).trans (by rw [← mul_assoc]; exact hf)
  rw [ncard_diff (subset_univ _),ncard_univ,Nat.card_eq_fintype_card] at hh
  change n ≤ 2 * I.ncard
  have := X.rows
  have := Z.big
  omega

lemma Proper.receipt_card (X : Input R B n) (hA : Proper B A) (x : α) :
    44 * 2^26 * (receipt R B A x).ncard ≤ n^3 := by
  have h (j : Fin n) (i : ι) :
      {l | (j,i,l) ∈ receipt R B A x}.ncard ≤ n/10^10 := by
    let F := predict R A j i x
    by_cases hi : i ∈ shallow B n F
    · refine (ncard_le_ncard (show _ ⊆ {l | A i l ∈ F} from fun _ h ↦ h.2)).trans ?_
      rw [hA.row_card]
      exact (Nat.le_div_iff_mul_le (by decide)).mpr (by rw [mul_comm]; exact hi)
    have he : {l | (j,i,l) ∈ receipt R B A x} = ∅ := eq_empty_of_forall_notMem fun _ h ↦ hi h.1
    rw [he,ncard_empty]
    exact Nat.zero_le _
  have hr : Fintype.card ι ≤ n := by have := X.rows; omega
  have hc : (receipt R B A x).ncard ≤ n * (n * (n/10^10)) := by
    rw [count_prod]
    refine (few (b:=n*(n/10^10)) ?_).trans (by rw [Fintype.card_fin])
    intro j
    rw [count_prod]
    exact (few (h j)).trans (Nat.mul_le_mul_right _ hr)
  refine (Nat.mul_le_mul_left _ hc).trans ?_
  rw [mul_left_comm,mul_left_comm (44 * 2^26),show n^3 = n * (n*n) by ring]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

variable [Fintype α]

lemma Input.predict_turn (X : Input R B n) (hA : Proper B A)
    (hx : x ∈ hyper R A j \ column A j) (v : ι × Fin n) :
    predict R (turn j v A) j v.1 x = hyper R A j := by
  let T := (fun r ↦ A r j) '' (univ \ {v.1})
  have he : (fun r ↦ turn j v A r j) '' (univ \ {v.1}) = T :=
    Set.image_congr fun i hi ↦ turn_row A _ _ hi.2
  have ht : T ⊆ column A j := image_subset_range _ _
  have hh : (insert x T).ncard + 1 = n := by
    rw [ncard_insert_of_notMem (fun h ↦ hx.2 (ht h))]
    unfold T
    rw [ncard_image_of_injOn (hA.col j).injOn, ncard_diff_singleton_add_one (mem_univ _),
      ncard_univ,Nat.card_eq_fintype_card]
    exact X.rows
  have hs := insert_subset hx.1 (ht.trans (col_sub _ _ _))
  rw [predict,he,R.cl_eq hs (by
    rw [X.paving _ (by omega : (insert x T).ncard < n)]
    have := (X.wall hA j).2
    omega)]
  exact (X.wall hA j).1


namespace Seed
variable (D : Seed R B n) (X : Input R B n) (Z : Light B n)

def offers (A : ι → Fin n → α) (P : Set (Fin n)) (x : α) :=
  {u : Fin n × ι × Fin n | u.1 ∈ eligible R B A P x ∧
    u.2 ∈ D.options A P u.1 (shallow B n (hyper R A u.1))}

include X Z

lemma offer_card (hA : A ∈ D.space) (hP : P.ncard ≤ 2)
    (hx : n/10 ≤ (eligible R B A P x).ncard) :
    n^3 ≤ 44 * (D.offers A P x).ncard := by
  let E := eligible R B A P x
  let Q (j : Fin n) := D.options A P j (shallow B n (hyper R A j))
  have hd : E.ncard * n^2 ≤ 4 * (D.offers A P x).ncard := by
    change E.ncard * n^2 ≤ 4 * {u : Fin n × ι × Fin n | u.1 ∈ E ∧ u.2 ∈ Q u.1}.ncard
    rw [count_pairs,Finset.mul_sum]
    have he := Finset.sum_le_sum (s:=E.toFinset) fun j hj ↦
      (D.options_card X Z hA hP j _).2 (X.shallow_card Z (mem_toFinset.mp hj).2.1)
    rw [Finset.sum_const,smul_eq_mul,← ncard_eq_toFinset_card'] at he
    exact he
  change n/10 ≤ E.ncard at hx
  have hn := Z.big
  calc
    n^3 = n * n^2 := by ring
    _ ≤ 11 * E.ncard * n^2 := Nat.mul_le_mul_right _ (by omega)
    _ = 11 * (E.ncard * n^2) := by ring
    _ ≤ 11 * (4 * (D.offers A P x).ncard) := Nat.mul_le_mul_left _ hd
    _ = _ := by ring

lemma frequent (hP : P.ncard ≤ 2)
    (x : (ι → Fin n → α) → α) (hx : Stable P x) :
    Scarce n D.space (fun A ↦ 3*(n/10) ≤ (eligible R B A P (x A)).ncard) := by
  let E (q : ℕ) (A : ι → Fin n → α) := n/10 + 2*q ≤ (eligible R B A P (x A)).ncard
  apply pressure E (fun A _ h ↦ by unfold E; omega)
  intro q _
  refine transport (fun u : Fin n × ι × Fin n ↦ turn u.1 u.2) (fun _ ↦ turn_back _ _)
    (fun A ↦ D.offers A P (x A)) (fun A ↦ receipt R B A (x A))
    (n^3) 44 (by have := X.pos; positivity) ?_ ?_ ?_
  · rintro A ⟨hA,hq⟩
    exact D.offer_card X Z hA hP ((Nat.le_add_right _ _).trans hq)
  · rintro A ⟨hA,_⟩
    exact hA.1.receipt_card X (x A)
  rintro A ⟨hA,hq⟩ ⟨j,v⟩ ⟨hj,hi,hv,hok⟩
  have hp : x (turn j v A) = x A := hx.turn_eq hj.1 hv A
  refine ⟨⟨D.mem_turn hA hok,?_⟩,?_⟩
  · change E q (turn j v A)
    unfold E at hq ⊢
    rw [hp]
    have := eligible_loss R B A P (x A) j v
    omega
  change (j,v) ∈ receipt R B (turn j v A) (x (turn j v A))
  rw [hp]
  simp only [receipt,mem_setOf_eq,X.predict_turn hA.1 hj.2.2 v,turn_dst]
  exact ⟨hi,col_sub _ _ _ (column_mem _ _ _)⟩

end Seed
end Rota.Delta.Pave
