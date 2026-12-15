import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fintype.Sum

/-!
# Complementary nonsingular minors over an arbitrary field

Expand one column at a time into its projections on the two coordinate
blocks. A surviving term supplies the required partition of the labels.
-/
noncomputable section
namespace Rota.Block
open Matrix
open scoped Classical
variable {I J H K : Type*} [Field K]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]


abbrev Sq (I K : Type*) := Matrix I I K

theorem entry_perm (M : Sq I K) (h : M.det ≠ 0) : ∃ p : Equiv.Perm I, ∀ i, M i (p i) ≠ 0 := by
  rw [← Matrix.det_transpose,Matrix.det_apply'] at h
  obtain ⟨p,_,hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h' := right_ne_zero_of_mul hp
  exact ⟨p,fun i ↦ Finset.prod_ne_zero_iff.mp h' i (Finset.mem_univ _)⟩

lemma perm_det (M : Sq I K) (p : Equiv.Perm I) (h : M.det ≠ 0) :
    (M.submatrix id p).det ≠ 0 := by
  rw [det_permute']
  apply mul_ne_zero _ h
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with he|he <;> simp [he]

def project (L : I → Prop) (d : Prop) (M : Sq I K) (j : I) : I → K :=
  fun i => if L i ↔ d then M i j else 0

theorem surviving (L : I → Prop) (M : Sq I K) (h : M.det ≠ 0) :
    ∃ N : Sq I K, N.det ≠ 0 ∧ ∀ j, ∃ d, ∀ i, N i j = project L d M j i := by
  have aux (s : Finset I) : ∃ N : Sq I K, N.det ≠ 0 ∧
      (∀ j ∈ s, ∃ d, ∀ i, N i j = project L d M j i) ∧
      ∀ j ∉ s, ∀ i, N i j = M i j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨M,h,by simp,fun _ _ _ => rfl⟩
    | @insert j s hj ih =>
      obtain ⟨N,hn,hs,ho⟩ := ih
      have he : project L True M j + project L False M j = fun i => N i j := by
        funext i
        by_cases hi : L i <;> simp [project,hi,ho j hj]
      have hu : ∃ d, (N.updateCol j (project L d M j)).det ≠ 0 := by
        by_contra! ht
        apply hn
        have hh := det_updateCol_add N j (project L True M j) (project L False M j)
        rw [he,updateCol_eq_self,ht True,ht False,add_zero] at hh
        exact hh
      obtain ⟨d,hd⟩ := hu
      refine ⟨_,hd,?_,?_⟩
      · intro k hk
        by_cases ek : k = j
        · subst k
          exact ⟨d,fun i => updateCol_self⟩
        obtain ⟨b,hb⟩ := hs k ((Finset.mem_insert.mp hk).resolve_left ek)
        exact ⟨b,fun i => (updateCol_ne ek).trans (hb i)⟩
      intro k hk i
      have he' : k ≠ j ∧ k ∉ s := by simpa using hk
      exact (updateCol_ne he'.1).trans (ho k he'.2 i)
  obtain ⟨N,hn,hs,_⟩ := aux Finset.univ
  exact ⟨N,hn,fun j => hs j (Finset.mem_univ j)⟩

def lo (M : Sq (I ⊕ J) K) (p : Equiv.Perm (I ⊕ J)) := M.submatrix Sum.inl (p ∘ Sum.inl)
def hi (M : Sq (I ⊕ J) K) (p : Equiv.Perm (I ⊕ J)) := M.submatrix Sum.inr (p ∘ Sum.inr)

theorem complementary (M : Sq (I ⊕ J) K) (h : M.det ≠ 0) :
    ∃ p : Equiv.Perm (I ⊕ J), (lo M p).det ≠ 0 ∧ (hi M p).det ≠ 0 := by
  let L : I ⊕ J → Prop := Sum.elim (fun _ => True) (fun _ => False)
  obtain ⟨N,hn,hs⟩ := surviving L M h
  obtain ⟨p,hp⟩ := entry_perm N hn
  have he (a b : I ⊕ J) : N a (p b) = if L a ↔ L b then M a (p b) else 0 := by
    obtain ⟨d,hd⟩ := hs (p b)
    have hb := hp b
    rw [hd, project] at hb
    have ht : L b ↔ d := of_not_not fun h' => hb (if_neg h')
    rw [hd,project,propext ht]
  have heq : N.submatrix id p = Matrix.fromBlocks (lo M p) 0 0 (hi M p) := by
    ext a b
    rw [submatrix_apply,id_eq,he]
    cases a <;> cases b <;> simp [L,lo,hi]
  have hu := perm_det N p hn
  rw [heq,det_fromBlocks_zero₂₁] at hu
  exact ⟨p,left_ne_zero_of_mul hu,right_ne_zero_of_mul hu⟩

end Rota.Block
