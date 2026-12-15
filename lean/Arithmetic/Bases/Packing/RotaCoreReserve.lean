import Arithmetic.Bases.Packing.RotaCorePotential
import Arithmetic.Bases.LabelledGirth.RotaGirthSeedChoice

/-! Extending the reservation in each row as the common set shrinks. -/
noncomputable section
open scoped Classical
namespace Rota.Concentrated
open Set Matroid Girth Regular
variable {α β ι : Type*} [Fintype α] [Fintype ι]
    {M : Matroid α} {p : α → β} {c a : α → ι} {E I A : Set ι}
    {D R F X : Set α} {U : Set β} {n d t : ℕ}

def Reserve (M : Matroid α) (c : α → ι) (F R : Set α) :=
  ∀ i, (M.contract F).IsBase (part R c i)

omit [Fintype α] in
lemma Input.rk (h : Input M c n) : Girth.rk M Set.univ = n := by
  rw [Girth.rk,← h.ground,M.eRk_ground,h.rank,ENat.toNat_coe]

omit [Fintype α] [Fintype ι] in
lemma reserve_empty (M : Matroid α) (c : α → ι) :
    Reserve M c Set.univ ∅ := by
  intro i
  obtain ⟨B,hB⟩ := M.exists_isBase
  have hu := hB.spanning.contract Set.univ
  rw [Set.diff_univ] at hu
  rw [show part ∅ c i = ∅ by simp [part]]
  exact hu.isBase_of_indep (Matroid.empty_indep _)

omit [Fintype α] in
lemma Reserve.extend (h : Input M c n) (r : Reserve M c F R) (hx : X ⊆ F) :
    ∃ S, R ⊆ S ∧ Reserve M c X S := by
  have aux (i : ι) := Seed.extend (h.base i) hx
    (show part R c i ⊆ fiber c i from fun _ h ↦ h.2) (r i)
  choose S hs hi hh using aux
  let T := {x | x ∈ S (c x)}
  refine ⟨T,fun x hx ↦ hs (c x) ⟨hx,rfl⟩,?_⟩
  intro i
  have he : part T c i = S i := by
    ext x
    exact ⟨fun hx ↦ hx.2 ▸ (show x ∈ S (c x) from hx.1),
      fun hx ↦ ⟨(show x ∈ S (c x) by rw [show c x = i from hi i hx]; exact hx),hi i hx⟩⟩
  rw [he]
  exact hh i

lemma Reserve.size (h : Input M c n) (r : Reserve M c F R) (i : ι) :
    (part R c i).ncard = n - rk M F :=
  base_size (Seed.quotient_rank h.ground h.rk F) (r i)

lemma Reserve.mass (h : Input M c n) (r : Reserve M c F R) (E : Set ι) :
    (R ∩ cohort c E).ncard = E.ncard * (n - rk M F) := by
  rw [count_rows]
  simp_rw [r.size h]
  rw [Finset.sum_const,smul_eq_mul,Set.ncard_eq_toFinset_card']

omit [Fintype α] [Fintype ι] in
lemma Groups.count (r : Groups E I A n t) (s : Near p c U E n d t) :
    A.ncard ≤ I.ncard + E.ncard ∧ I.ncard + E.ncard ≤ 2*(I.ncard - t) ∧
      0 < I.ncard - t := by
  have := r.wi
  have := r.wa
  have := s.pos
  have := s.small
  have := s.tiny
  omega

lemma small_value (h : Input M c n) (r : Groups E I A n t) (s : Near p c U E n d t)
    (hx : potential M c E I A D a X ≤ (I.ncard + E.ncard)*n) :
    (cohort c I \ X).ncard + value M D a A X ≤
      (I.ncard + E.ncard)*(n-rk M X) ∧
    value M D a A X ≤ E.ncard * (n-rk M X) := by
  rw [potential_expand _ _ _ _ _ _ _ _ (r.count s).1] at hx
  have h₁ : (cohort c I \ X).ncard + value M D a A X ≤
      (I.ncard + E.ncard)*(n-rk M X) := by
    rw [Nat.mul_sub]
    omega
  refine ⟨h₁,?_⟩
  rw [Nat.add_mul] at h₁
  have := h.outside X I
  omega

lemma row_frequency (h : Input M c n) (g : Geometry M p n d)
    (s : Near p c U E n d t) (I : Set ι) {z : β} (hz : z ∈ U) :
    I.ncard - t ≤ (part (cohort c I) p z).ncard := by
  have h₁ : (fiber p z \ cohort c I).ncard ≤ Iᶜ.ncard := by
    refine Set.ncard_le_ncard_of_injOn c (fun _ hx ↦ hx.2) ?_
    intro x hx y hy he
    exact h.clean g (c y) he rfl ((show p x = z from hx.1).trans (show p y = z from hy.1).symm)
  have h₂ : fiber p z ⊆ (fiber p z \ cohort c I) ∪ part (cohort c I) p z := by
    intro x hx
    by_cases hi : x ∈ cohort c I
    · exact .inr ⟨hi,hx⟩
    · exact .inl ⟨hx,hi⟩
  have h₃ := (ncard_le_ncard h₂).trans (ncard_union_le _ _)
  have h₄ := ncard_add_ncard_compl I
  rw [Nat.card_eq_fintype_card,h.card] at h₄
  have := s.frequent z hz
  omega

def absentPoints (U : Set β) (p : α → β) (X : Set α) := U \ (p '' X)

lemma missing_common [Fintype β] (h : Input M c n) (g : Geometry M p n d)
    (r : Groups E I A n t) (s : Near p c U E n d t)
    (hx : potential M c E I A D a X ≤ (I.ncard + E.ncard)*n) :
    (U \ (p '' X)).ncard ≤ 2 * (n-rk M X) := by
  let Z := absentPoints U p X
  have hs : cohort c I ∩ cohort p Z ⊆ cohort c I \ X :=
    fun x hx ↦ ⟨hx.1,fun he ↦ hx.2.2 ⟨x,he,rfl⟩⟩
  obtain ⟨_,hu,hp⟩ := r.count s
  have hcnt := count_rows (cohort c I) p Z
  apply Nat.le_of_mul_le_mul_left _ hp
  change (I.ncard-t)*Z.ncard ≤ (I.ncard-t)*(2*(n-rk M X))
  calc
    _ = ∑ _z ∈ Z.toFinset, (I.ncard - t) := by
      rw [Finset.sum_const,smul_eq_mul,Set.ncard_eq_toFinset_card' Z,Nat.mul_comm]
    _ ≤ ∑ z ∈ Z.toFinset, (part (cohort c I) p z).ncard :=
      Finset.sum_le_sum fun z hz ↦ row_frequency h g s I (z := z) (Set.mem_toFinset.mp hz).1
    _ = (cohort c I ∩ cohort p Z).ncard := hcnt.symm
    _ ≤ (cohort c I \ X).ncard := ncard_le_ncard hs
    _ ≤ (I.ncard+E.ncard)*(n-rk M X) :=
      (Nat.le_add_right _ _).trans (small_value h r s hx).1
    _ ≤ 2*(I.ncard-t)*(n-rk M X) := Nat.mul_le_mul_right _ hu
    _ = _ := by rw [Nat.mul_comm 2 (I.ncard-t), Nat.mul_assoc]

end Rota.Concentrated
