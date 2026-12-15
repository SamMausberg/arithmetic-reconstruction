import Mathlib.Algebra.BigOperators.Fin
import Arithmetic.Bases.Prefix.DeltaLastRows
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Atomic certificates on pairs and triangles. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α : Type*} [Finite α] {R : Rank α} {B X : Set α}
  {a b c x y z : α}

omit [Finite α] in
lemma Rank.pair_sum (hxy : R {x,y} = 2) (S : Set α) :
    R S ≤ R.over {x} S + R.over {y} S := by
  have hi := R.mono (show S ⊆ ({x} ∪ S) ∩ ({y} ∪ S) from
    subset_inter subset_union_right subset_union_right)
  have hu := R.mono (show {x,y} ⊆ ({x} ∪ S) ∪ ({y} ∪ S) from
    pair_subset_iff.mpr ⟨Or.inl (Or.inl rfl),Or.inr (Or.inl rfl)⟩)
  have hh := R.sub ({x} ∪ S) ({y} ∪ S)
  have h₁ := R.over_add {x} S
  have h₂ := R.over_add {y} S
  have h₃ := R.singleton x
  have h₄ := R.singleton y
  omega

lemma Last.pair (hn : R univ = 2) (hb : B.ncard = 2) (hX : R.Base X) :
    Last R B X := by
  obtain ⟨x,y,hxy,rfl⟩ := ncard_eq_two.mp ((R.base_ncard hX).trans hn)
  have hp := hX.1.trans hn
  obtain ⟨hx,hy⟩ := R.pair_live hp
  let f : Fin 2 → α := ![x,y]
  have hf : BijOn f univ {x,y} := by
    apply bijOn_of_inj (by rw [ncard_univ,Nat.card_fin,ncard_pair hxy])
    · intro i _
      fin_cases i <;> simp [f]
    · intro i _ j _
      fin_cases i <;> fin_cases j <;> simp [f,hxy,hxy.symm]
  refine ⟨Fin 2,inferInstance,⟨⟨f,fun _ ↦ B,hf,fun _ ↦ subset_rfl,fun _ ↦ hb,?_,?_,?_⟩⟩⟩
  · intro b hb
    simp [hb,ncard_univ]
  · intro i
    rw [diff_self,insert_empty_eq,hn]
    fin_cases i
    · exact congrArg (· + 1) (show R {x} = 1 from hx)
    · exact congrArg (· + 1) (show R {y} = 1 from hy)
  · intro S
    simp only [diff_self,insert_empty_eq,Fin.sum_univ_two]
    exact Rank.pair_sum hp S

lemma bij_three (hc : ({a,b,c} : Set α).ncard = 3) :
    BijOn (![a,b,c] : Fin 3 → α) univ {a,b,c} := by
  have hh (u v w : α) : ({u,v,w} : Set α).ncard = 3 → u ≠ v := by
    rintro h rfl
    rw [insert_eq_of_mem (mem_insert _ _)] at h
    have ht := ncard_insert_le u {w}
    rw [ncard_singleton] at ht
    omega
  have hab := hh a b c hc
  have hac := hh a c b (by rw [triple_perm_right]; exact hc)
  have hbc := hh b c a (by rw [triple_cycle']; exact hc)
  apply bijOn_of_inj (by rw [ncard_univ,Nat.card_fin,hc])
  · intro i _
    fin_cases i <;> simp
  intro i _ j _
  fin_cases i <;> fin_cases j <;>
    simp [hab,hac,hbc,hab.symm,hac.symm,hbc.symm]

lemma Last.triangle (hB : R.Base {a,b,c}) (hn : R univ = 3)
    (hc : ({x,y,z} : Set α).ncard = 3) (h : R.Triangle a b c x y z) :
    Last R {a,b,c} {x,y,z} := by
  let B : Set α := {a,b,c}
  let g : Fin 3 → α := ![a,b,c]
  let f : Fin 3 → α := ![x,y,z]
  let gap (i : Fin 3) := B \ {g i}
  have hb : B.ncard = 3 := (R.base_ncard hB).trans hn
  have hg : BijOn g univ B := bij_three hb
  have he (i) : insert (f i) (B \ gap i) = {g i,f i} := by
    unfold gap
    rw [diff_diff_cancel_left (singleton_subset_iff.mpr (hg.mapsTo (mem_univ i))),
      pair_comm]
  refine ⟨Fin 3,inferInstance,⟨⟨f,gap,bij_three hc,fun _ ↦ diff_subset,?_,?_,?_,?_⟩⟩⟩
  · intro i
    have hh := ncard_diff_singleton_add_one (hg.mapsTo (mem_univ i))
    unfold gap
    omega
  · intro u hu
    obtain ⟨j,_,rfl⟩ := hg.surjOn hu
    have hu' : g j ∈ B := hu
    have hh : {i | g j ∈ gap i} = ({j} : Set (Fin 3))ᶜ := by
      ext i
      have hi : g j = g i ↔ i = j :=
        ⟨fun h ↦ (hg.injOn (mem_univ _) (mem_univ _) h).symm,fun h ↦ h ▸ rfl⟩
      simp [gap,hu',hi]
    have ht := ncard_add_ncard_compl ({j} : Set (Fin 3))
    rw [ncard_singleton,Nat.card_fin] at ht
    rw [hh]
    omega
  · intro i
    change R (insert (f i) (B \ gap i)) + 1 = _
    rw [he,hn]
    fin_cases i
    · exact congrArg (· + 1) h.ax
    · exact congrArg (· + 1) h.by'
    · exact congrArg (· + 1) h.cz
  · intro S
    change R S ≤ ∑ i, R.over (insert (f i) (B \ gap i)) S
    simp_rw [he]
    rw [Fin.sum_univ_three]
    exact h.sum hn S

end Rota.Delta
