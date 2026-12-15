import Arithmetic.Bases.Packing.RotaWidth
import Arithmetic.Bases.LabelledGirth.RotaGirthPowerEnd
import Arithmetic.Bases.Arrays.RotaRegularMatch
import Arithmetic.Bases.LabelledGirth.RotaGirthLocalRows
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Two prescribed labels and a second row of alternatives

The labels u and v lie in row i. Row j is allowed to change when
switching u to v. All other rows are filled by a common greedy completion.
-/
noncomputable section
namespace Rota.Girth.River.Pair
open Set Matroid Pivot
open scoped Classical

variable {α ι : Type*} [Fintype α] [Fintype ι] {M : Matroid α} {c : α → ι}
    {n m : ℕ} {u v x y : α} {i j l : ι} {U S Q : Set α} {w : α → ℝ}

structure Data (M : Matroid α) (c : α → ι) (n : ℕ) : Prop where
  ground : M.E = univ
  rank : rk M univ = n
  rows : Fintype.card ι = n
  base : ∀ i, M.IsBase (fiber c i)

def gap (M : Matroid α) (c : α → ι) (U : Set α) (i : ι) :=
  rk M U - (fiber c i ∩ U).ncard

def level (w : α → ℝ) (t : ℝ) := {x | t ≤ w x}

def residual (M : Matroid α) (u v : α) (U : Set α) := rk M ({u,v} ∪ U) - 2

def loss (M : Matroid α) (S U : Set α) := rk M U - (S ∩ U).ncard

def other (i j : ι) := {l | l ≠ i ∧ l ≠ j}

structure Rainbow (M : Matroid α) (c : α → ι) (S : Set α) : Prop where
  base : M.IsBase S
  inj : InjOn c S

structure Both (M : Matroid α) (c : α → ι) (u v : α) (j : ι) (A B : Set α) : Prop where
  left : Rainbow M c A
  right : Rainbow M c B
  shape : ∃ Q p q, c p = j ∧ c q = j ∧ A = insert p (insert u Q) ∧ B = insert q (insert v Q)

omit [Fintype α] in
lemma Data.every (h : Data M c n) (x : α) : x ∈ M.E := by simp [h.ground]

lemma Data.gap_eq (h : Data M c n) (U : Set α) (i : ι) :
    gap M c U i + (fiber c i ∩ U).ncard = rk M U := by
  have hu := (h.base i).indep.subset (show fiber c i ∩ U ⊆ fiber c i from inter_subset_left)
  have he := rk_mono M (show fiber c i ∩ U ⊆ U from inter_subset_right)
  rw [rk_of_indep hu] at he
  exact Nat.sub_add_cancel he

lemma Data.total (h : Data M c n) (U : Set α) :
    ∑ i, gap M c U i = n*rk M U - U.ncard := by
  have hv : ∑ i, (fiber c i ∩ U).ncard = U.ncard := by
    rw [Regular.count_all _ c]
    apply Finset.sum_congr rfl
    intro i _
    rw [Set.inter_comm]
    rfl
  have hh := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ ↦ h.gap_eq U i)
  rw [Finset.sum_add_distrib,hv,Finset.sum_const,Finset.card_univ,h.rows,smul_eq_mul] at hh
  omega

lemma Data.select (h : Data M c n) (hw : α → ℝ) (j : ι) (hs : rk M S < n) :
    ∃ p : α, c p = j ∧ p ∉ M.closure S ∧
      ∀ x : α, c x = j → x ∉ M.closure S → hw x ≤ hw p := by
  let X := fiber c j \ M.closure S
  have hn : X.Nonempty := by
    by_contra h0
    have he : fiber c j ⊆ M.closure S := fun x hx ↦ by_contra fun ht ↦ h0 ⟨x,hx,ht⟩
    have hl := rk_mono M he
    rw [← rk_closure M (fiber c j), (h.base j).closure_eq, h.ground,
      h.rank,rk_closure] at hl
    exact hs.not_ge hl
  obtain ⟨p,hp,hm⟩ := Finset.exists_max_image X.toFinset hw
    (by obtain ⟨q,hq⟩ := hn; exact ⟨q,mem_toFinset.mpr hq⟩)
  exact ⟨p,(mem_toFinset.mp hp).1,(mem_toFinset.mp hp).2,
    fun x hx hn ↦ hm x (mem_toFinset.mpr ⟨hx,hn⟩)⟩

omit [Fintype α] in
lemma Data.large (h : Data M c n) (hu : c u = i) (hv : c v = i) :
    M.Indep ({u,v} : Set α) :=
  (h.base i).indep.subset (by rintro _ (rfl|rfl) <;> assumption)

lemma Data.floor (h : Data M c n) (l : ι) (u v : α) (U : Set α) :
    rk M ({u,v} ∪ U) ≤ rk M ({u,v} ∪ (fiber c l ∩ U)) + gap M c U l := by
  let A := {u,v} ∪ (fiber c l ∩ U)
  have hh := Power.submodular M A U
  have hsub : fiber c l ∩ U ⊆ A ∩ U :=
    subset_inter subset_union_right inter_subset_right
  have hb := rk_mono M hsub
  rw [rk_of_indep ((h.base l).indep.subset inter_subset_left)] at hb
  have he : A ∪ U = {u,v} ∪ U := by rw [show A = _ from rfl, union_assoc,union_eq_self_of_subset_left inter_subset_right]
  rw [he] at hh
  change _ ≤ rk M A + _
  have := h.gap_eq U l
  omega

omit [Fintype α] [Fintype ι] in
lemma inject_add {S : Set α} (hi : InjOn c S) (hx : ∀ y ∈ S, c y ≠ c x) :
    InjOn c (insert x S) := by
  rintro a (rfl|ha) b (rfl|hb) he
  · rfl
  · exact (hx _ hb he.symm).elim
  · exact (hx _ ha he).elim
  exact hi ha hb he

end Rota.Girth.River.Pair
