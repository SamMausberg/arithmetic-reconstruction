import Arithmetic.Bases.FinalRow.RotaGPRank

open Matrix Module Submodule Set
open scoped Classical

noncomputable section
namespace Rota.Field5.GP

variable {K : Type*} [Field K]

/-! A vertex and its four neighbors form a basis. -/

def star (x : Vec K) (f : Row → Vec K) : Idx → Vec K := Fin.cons x f

lemma star_independent {x : Vec K} {f : Row → Vec K} (u : Row → Vec K)
    (hx : x ≠ 0) (hz : ∀ i, x ⬝ᵥ u i = 0)
    (hf : ∀ i j, f i ⬝ᵥ u j = 0 ↔ i ≠ j) :
    LinearIndependent K (star x f) := by
  rw [Fintype.linearIndependent_iff]
  intro c h
  rw [Fin.sum_univ_succ] at h
  change c 0 • x + ∑ i : Row, c i.succ • f i = 0 at h
  have h1 (i : Row) : c i.succ = 0 := by
    have hd := congrArg (fun z : Vec K ↦ z ⬝ᵥ u i) h
    simp only [add_dotProduct,smul_dotProduct,hz,mul_zero,zero_add,sum_dotProduct,
      smul_eq_mul,zero_dotProduct] at hd
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at hd
    · exact (mul_eq_zero.mp hd).resolve_right (mt (hf i i).1 (not_not_intro rfl))
    · intro j _ hji
      rw [(hf j i).2 hji,mul_zero]
  have h0 : c 0 = 0 := by
    simp only [h1, zero_smul, Finset.sum_const_zero,add_zero] at h
    exact (smul_eq_zero.mp h).resolve_right hx
  exact Fin.cases h0 h1

def flip (s : Cub) (i : Row) : Cub := Function.update s i (!(s i))

lemma flip_at (s : Cub) (i j : Row) : flip s i j = s j ↔ i ≠ j := by
  by_cases h : i = j
  · subst j
    simp [flip]
  simp [flip,h,Ne.symm h]

lemma opp_flip (s : Cub) (i : Row) : opp (flip s i) = flip (opp s) i := by
  ext j
  by_cases h : j = i
  · subst j
    simp [opp,flip]
  simp [opp,flip,h]

variable {m : Row → Bool → Vec K} {F : Cub → Vec K}

lemma Pattern.cube_nz (p : Pattern m F) (s : Cub) : F s ≠ 0 := by
  intro eq
  apply p.nz (s:=s) (i:=0) (b:=!(s 0)) (by simp)
  rw [eq,zero_dotProduct]

lemma Pattern.star_independent (p : Pattern m F) (s : Cub) :
    LinearIndependent K (star (F s) (fun i ↦ F (flip s i))) :=
  GP.star_independent (fun i ↦ m i (s i)) (p.cube_nz s)
    (fun _ ↦ p.zero rfl) (fun i j ↦ (p _ _ _).trans (flip_at s i j))

lemma Pattern.neighbors_independent (p : Pattern m F) (s : Cub) :
    LinearIndependent K (fun i ↦ F (flip s i)) :=
  (p.star_independent s).comp Fin.succ (Fin.succ_injective _)

lemma Pattern.opposite_independent (p : Pattern m F) (s : Cub) :
    LinearIndependent K ![F s,F (opp s)] := by
  apply pair_indep (p.cube_nz s)
  intro t eq
  apply p.nz (s:=opp s) (i:=0) (b:=s 0) (by simp [opp])
  rw [← eq,smul_dotProduct,p.zero rfl,smul_zero]

private def outside (i : Row) : Idx → Row × Bool :=
  ![(i+1,false),(i+1,true),(i+2,false),(i+2,true),(i+3,false)]

private lemma outside_inj : ∀ i, Function.Injective (outside i) := by decide +kernel
private lemma outside_ne : ∀ i j, i ≠ (outside i j).1 := by decide +kernel

lemma Pattern.adj_pair_independent (p : Pattern m F) (s : Cub) (i : Row) :
    LinearIndependent K ![F s,F (flip s i)] := by
  apply pair_indep (p.cube_nz s)
  intro t eq
  apply p.nz (s:=flip s i) (i:=i) (b:=s i) (by simp [flip])
  rw [← eq,smul_dotProduct,p.zero rfl,smul_zero]

lemma adjacent_independent (h : General m) (p : Pattern m F) (s : Cub) (i : Row) :
    LinearIndependent K ![F s, F (opp s), F (flip s i), F (opp (flip s i))] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_four] at hc
  change c 0 • F s + c 1 • F (opp s) + c 2 • F (flip s i) +
    c 3 • F (opp (flip s i)) = 0 at hc
  rw [opp_flip, add_right_comm _ (c 1 • _), add_assoc _ (c 1 • _)] at hc
  have hz : c 0 • F s + c 2 • F (flip s i) = 0 := by
    apply h.annihilate (outside i) (outside_inj i)
    intro k
    let j := (outside i k).1
    let b := (outside i k).2
    have ne : i ≠ j := outside_ne i k
    change _ ⬝ᵥ m j b = 0
    by_cases e : s j = b
    · simp [add_dotProduct, smul_dotProduct, p.zero e, p.zero ((flip_at _ _ _).2 ne |>.trans e)]
    · have e' : opp s j = b := (show ∀ a b : Bool, a ≠ b → (!a) = b by decide) _ _ e
      rw [eq_neg_of_add_eq_zero_left hc, neg_dotProduct]
      simp [add_dotProduct, smul_dotProduct, p.zero e', p.zero ((flip_at _ _ _).2 ne |>.trans e')]
  rw [hz,zero_add] at hc
  obtain ⟨h0,h2⟩ := LinearIndependent.pair_iff.1 (p.adj_pair_independent s i) _ _ hz
  obtain ⟨h1,h3⟩ := LinearIndependent.pair_iff.1 (p.adj_pair_independent (opp s) i) _ _ hc
  intro k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

end Rota.Field5.GP
