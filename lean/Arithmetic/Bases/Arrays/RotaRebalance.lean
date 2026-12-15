import Arithmetic.Bases.Arrays.RotaRebalanceCycle
import Arithmetic.Bases.Arrays.RotaPartial
import Arithmetic.Bases.Arrays.RotaRegularMatch
import Mathlib.Tactic.Linarith

/-!
# Rebalancing partially rainbow bases

Minimize the sum of squared designated loads while preserving the row
condition on all designated labels except one. If the heavy column has
load greater than twice the light load plus one, its movable part can be
chosen to exclude every color already present in the light column.
-/

noncomputable section
namespace Rota.SparseRows
open Set Matroid Regular
open scoped Classical

variable {α ι : Type*} {M : Matroid α} {T X Z : Set α} {b c : α → ι}
    {f : α} {j l : ι} {t : ℕ}

private def near (T : Set α) (f : α) (c b : α → ι) : Prop :=
  ∀ x ∈ T \ {f}, ∀ y ∈ T \ {f}, b x = b y → c x = c y → x = y

private def move (b : α → ι) (j l : ι) (X Z : Set α) (x : α) :=
  if x ∈ X then l else if x ∈ Z then j else b x

private lemma move_eq (hjl : j ≠ l) (hx : X ⊆ part T b j) (hz : Z ⊆ fiber b l \ T) :
    let a := move b j l X Z
    fiber a j = (fiber b j \ X) ∪ Z ∧
    fiber a l = (fiber b l \ Z) ∪ X ∧
    (∀ i, i ≠ j → i ≠ l → fiber a i = fiber b i) ∧
    part T a j = part T b j \ X ∧ part T a l = part T b l ∪ X ∧
    ∀ i, i ≠ j → i ≠ l → part T a i = part T b i := by
  have h1 (x : α) (h : x ∈ X) : x ∈ T ∧ b x = j := hx h
  have h2 (x : α) (h : x ∈ Z) : b x = l ∧ x ∉ T := hz h
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    try intro i hij hil
    ext x
    simp only [fiber,part,move,mem_setOf_eq,mem_diff,mem_union]
    specialize h1 x
    specialize h2 x
    split_ifs <;> grind

private lemma move_near (h : near T f c b) (hx : X ⊆ part T b j) (hz : Z ⊆ fiber b l \ T)
    (hs : ∀ x ∈ X, x ≠ f → c x ∉ c '' part T b l) : near T f c (move b j l X Z) := by
  intro x xt y yt he hc
  have hnx : x ∉ Z := fun hz' => (hz hz').2 xt.1
  have hny : y ∉ Z := fun hz' => (hz hz').2 yt.1
  simp only [move,if_neg hnx,if_neg hny] at he
  by_cases hxx : x ∈ X <;> by_cases hyx : y ∈ X <;> simp only [hxx,hyx,if_true,if_false] at he
  · exact h x xt y yt ((hx hxx).2.trans (hx hyx).2.symm) hc
  · exact False.elim (hs x hxx xt.2 ⟨y,⟨yt.1,he.symm⟩,hc.symm⟩)
  · exact False.elim (hs y hyx yt.2 ⟨x,⟨xt.1,he⟩,hc⟩)
  · exact h x xt y yt he hc

variable [Fintype α]

private lemma choose_movable (h : near T f c b)
    (hc : 2 * (part T b l).ncard + 1 < (part T b j).ncard) :
    ∃ A ⊆ part T b j, A.ncard = (part T b l).ncard + 1 ∧
      ∀ x ∈ A, x ≠ f → c x ∉ c '' part T b l := by
  let E := {x ∈ part T b j | x ≠ f ∧ c x ∈ c '' part T b l}
  have he : E.ncard ≤ (part T b l).ncard := by
    refine le_trans ?_ (ncard_image_le (f := c))
    refine ncard_le_ncard_of_injOn c (fun _ h => h.2.2) ?_
    intro x hx y hy eq
    exact h x ⟨hx.1.1,hx.2.1⟩ y ⟨hy.1.1,hy.2.1⟩ (hx.1.2.trans hy.1.2.symm) eq
  have hs : E ⊆ part T b j := fun _ hx => hx.1
  have hf := ncard_diff_add_ncard_of_subset hs
  obtain ⟨A,ha,hc'⟩ := exists_subset_card_eq
    (show (part T b l).ncard + 1 ≤ (part T b j \ E).ncard by omega)
  exact ⟨A,ha.trans diff_subset,hc',fun x hx hn hy =>
    (ha hx).2 ⟨(ha hx).1,hn,hy⟩⟩

private lemma shuffle (hb : ∀ k, M.IsBase (fiber b k)) (h : near T f c b)
    (hc : 2 * (part T b l).ncard + 1 < (part T b j).ncard) :
    ∃ a : α → ι, (∀ k, M.IsBase (fiber a k)) ∧ near T f c a ∧
      (part T a j).ncard^2 + (part T a l).ncard^2 <
        (part T b j).ncard^2 + (part T b l).ncard^2 ∧
      ∀ i, i ≠ j → i ≠ l → part T a i = part T b i := by
  have hjl : j ≠ l := by rintro rfl; omega
  obtain ⟨A,ha,hcard,hs⟩ := choose_movable h hc
  have hd : Disjoint (fiber b j) (fiber b l) :=
    Set.disjoint_left.mpr (fun x hx hy => hjl ((show b x = j from hx).symm.trans hy))
  have hA : A ⊆ fiber b j := fun _ h => (ha h).2
  have he : fiber b l \ (fiber b l \ T) = part T b l := by
    ext x; simp [part,fiber]; grind
  have hsize : (fiber b l \ (fiber b l \ T)).ncard < A.ncard := by rw [he,hcard]; omega
  obtain ⟨X,hx,Z,hz,hxn,-,hj',hl'⟩ :=
    movable_exchange (hb j) (hb l) hd hA diff_subset hsize
  have hx' := hx.trans ha
  obtain ⟨ej,el,ei,uj,ul,ui⟩ := move_eq hjl hx' hz
  refine ⟨move b j l X Z, ?_, move_near h hx' hz (fun x h => hs x (hx h)), ?_, ui⟩
  · intro i
    by_cases hij : i = j
    · subst i; rw [ej]; exact hj'
    by_cases hil : i = l
    · subst i; rw [el]; exact hl'
    rw [ei i hij hil]
    exact hb i
  · have hd' : Disjoint (part T b l) X := Set.disjoint_left.mpr
      (fun x hl hx => hjl ((hx' hx).2.symm.trans hl.2))
    rw [uj,ul,ncard_union_eq hd']
    have hxp := (ncard_pos (Set.toFinite X)).mpr hxn
    have hxu := ncard_le_ncard hx
    have hsum := ncard_diff_add_ncard_of_subset hx'
    have hlt : (part T b l).ncard < (part T b j \ X).ncard := by omega
    rw [← hsum]
    nlinarith [Nat.mul_lt_mul_of_pos_right hlt hxp]

variable [Fintype ι]

omit [Fintype α] in
private lemma smaller (hjl : j ≠ l) (a b : α → ι)
    (hlt : (part T a j).ncard^2 + (part T a l).ncard^2 <
      (part T b j).ncard^2 + (part T b l).ncard^2)
    (heq : ∀ i, i ≠ j → i ≠ l → part T a i = part T b i) :
    (∑ i, (part T a i).ncard^2) < ∑ i, (part T b i).ncard^2 := by
  let I := Finset.univ.erase l
  have hj : j ∈ I := Finset.mem_erase.mpr ⟨hjl,Finset.mem_univ _⟩
  have eq (c : α → ι) : (∑ i, (part T c i).ncard^2) =
      (∑ i ∈ I.erase j, (part T c i).ncard^2) +
      ((part T c j).ncard^2 + (part T c l).ncard^2) := by
    rw [← add_assoc, Finset.sum_erase_add _ _ hj]
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ l)).symm
  rw [eq a,eq b]
  apply Nat.add_lt_add_of_le_of_lt _ hlt
  apply le_of_eq
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [heq i (Finset.mem_erase.mp hi).1 (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1]

theorem rebalance_average (M : Matroid α) (c : α → ι) (T : Set α) (f : α) (t : ℕ)
    (ht : T.ncard ≤ t * Fintype.card ι) (h : PartialPacking M c (T \ {f})) :
    ∃ b : α → ι, (∀ j, M.IsBase (fiber b j)) ∧
      (∀ x ∈ T \ {f}, ∀ y ∈ T \ {f}, b x = b y → c x = c y → x = y) ∧
      ∀ j, {x ∈ T | b x = j}.ncard ≤ 2*t+1 := by
  let G := Finset.univ.filter (fun b : α → ι => (∀ k, M.IsBase (fiber b k)) ∧ near T f c b)
  obtain ⟨b₀,hb₀,h₀⟩ := h
  have hg : G.Nonempty := ⟨b₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb₀,h₀⟩⟩
  let value (b : α → ι) := ∑ i, (part T b i).ncard^2
  obtain ⟨b,hb,hmin⟩ := G.exists_min_image value hg
  obtain ⟨hb',hn⟩ := (Finset.mem_filter.mp hb).2
  refine ⟨b,hb',hn,?_⟩
  intro j
  change (part T b j).ncard ≤ 2*t+1
  have hlight : ∃ l, (part T b l).ncard ≤ t := by
    by_contra! hno
    have hh := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
      ⟨j,Finset.mem_univ _⟩ (fun i _ => hno i)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm, ← count_all] at hh
    exact ht.not_gt hh
  obtain ⟨l,hl⟩ := hlight
  by_contra! hlarge
  have hjl : j ≠ l := by rintro rfl; omega
  obtain ⟨a,ha,ha',hlt,heq⟩ := shuffle hb' hn
    (show 2 * (part T b l).ncard + 1 < (part T b j).ncard by omega)
  exact (smaller hjl a b hlt heq).not_ge
    (hmin a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,ha'⟩))

theorem rebalance (M : Matroid α) (c : α → ι) (T : Set α) (f : α) (t : ℕ)
    (ht : ∀ i, {x ∈ T | c x = i}.ncard ≤ t) (h : PartialPacking M c (T \ {f})) :
    ∃ b : α → ι, (∀ j, M.IsBase (fiber b j)) ∧
      (∀ x ∈ T \ {f}, ∀ y ∈ T \ {f}, b x = b y → c x = c y → x = y) ∧
      ∀ j, {x ∈ T | b x = j}.ncard ≤ 2*t+1 := by
  apply rebalance_average M c T f t _ h
  rw [count_all T c]
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i)).trans_eq
    (by rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_comm])

theorem rebalance_done (M : Matroid α) (c : α → ι) (T : Set α) (t : ℕ)
    (ht : T.ncard ≤ t * Fintype.card ι) (h : PartialPacking M c T) :
    ∃ b : α → ι, (∀ j, M.IsBase (fiber b j)) ∧
      (∀ x ∈ T, ∀ y ∈ T, b x = b y → c x = c y → x = y) ∧
      ∀ j, {x ∈ T | b x = j}.ncard ≤ 2*t+1 := by
  by_cases he : T = Set.univ
  · subst T
    obtain ⟨b,hb,hs⟩ := h
    refine ⟨b,hb,hs,?_⟩
    intro j
    have eq (i : ι) : (part Set.univ b i).ncard = (fiber b j).ncard := by
      have hpart : part Set.univ b i = fiber b i := by ext; simp [part,fiber]
      rw [hpart,Set.ncard,Set.ncard,(hb i).encard_eq_eRank,(hb j).encard_eq_eRank]
    rw [count_all Set.univ b] at ht
    simp only [eq,Finset.sum_const,Finset.card_univ,smul_eq_mul] at ht
    have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
    have hl : (fiber b j).ncard ≤ t := by
      apply Nat.le_of_mul_le_mul_left _ hcard
      simpa only [Nat.mul_comm] using ht
    change (part Set.univ b j).ncard ≤ _
    rw [eq]
    omega
  · obtain ⟨f,-,hf⟩ := Set.not_subset.mp (show ¬ Set.univ ⊆ T from
      fun hu => he (Set.eq_univ_of_univ_subset hu))
    have hdiff : T \ {f} = T := by
      ext x
      simp only [mem_diff,mem_singleton_iff]
      exact ⟨fun hx => hx.1, fun hx => ⟨hx,fun e => hf (e ▸ hx)⟩⟩
    have h' := rebalance_average M c T f t ht (by rwa [hdiff])
    rwa [hdiff] at h'

end Rota.SparseRows
