import Arithmetic.Bases.Exceptional.RotaSumWitness

/-! The ordinary rows may use different representatives of
the same parallel classes. -/
noncomputable section
open Set Function
namespace Rota.Delta
variable {α ι : Type*} [Finite α] [Finite ι] {k n : ℕ}
  {R : Rank α} {B : Set α} {Y : ι → Set α}

def Covers (R : Rank α) (B O : Set α) : Prop :=
  ∀ b ∈ B, ∃ o ∈ O, b ∈ R.cl {o}

omit [Finite α] in
lemma Covers.self (R : Rank α) (B : Set α) : Covers R B B :=
  fun b hb => ⟨b,hb,R.subset_cl {b} (mem_singleton b)⟩

omit [Finite ι] in
lemma Covers.replace {O : Set α} (h : Covers R B O) (hb : R.Base B) (ho : R.Base O)
    (z : ι → α) (hz : range z = B) :
    ∃ v : ι → α, range v = O ∧ ∀ i, z i ∈ R.cl {v i} := by
  choose v hv hh using fun i => h (z i) (hz.subset ⟨i,rfl⟩)
  have hs : B ⊆ R.cl (range v) := by
    rw [← hz]
    rintro _ ⟨i,rfl⟩
    exact R.cl_mono (singleton_subset_iff.mpr (show v i ∈ range v from ⟨i,rfl⟩)) (hh i)
  have he := R.mono hs
  rw [R.cl_rank,hb.1] at he
  exact ⟨v,eq_of_subset_of_ncard_le (range_subset_iff.mpr hv)
    ((R.base_ncard ho).le.trans (he.trans (R.cap _))),hh⟩

theorem Supports.arrange (h : Supports α k n) (hR : R univ = n)
    (hi : Nat.card ι = n) (hb : R.Base B) (hy : ∀ i, R.Base (Y i))
    (e : Fin k ↪ ι) (ho : ∀ i, i ∉ range e → Covers R B (Y i)) :
    R.Arranged Y := by
  classical
  let S := (range e)ᶜ
  let t := Nat.card S
  have ht : t+k = n := by
    have hh := ncard_add_ncard_compl (range e)
    rw [ncard_range_of_injective e.injective,Nat.card_fin,hi] at hh
    change Nat.card S + k = n
    rw [Nat.card_coe_set_eq,Nat.add_comm]
    exact hh
  let d : Fin t ≃ S := (Finite.equivFinOfCardEq rfl).symm
  let f : Fin k ≃ range e := Equiv.ofInjective e e.injective
  let p := (Equiv.sumCongr f d).trans (Equiv.Set.sumCompl (range e))
  obtain ⟨z,x,hz,hx,hs⟩ := (h R hR B hb (fun a => Y (e a)) (fun a => hy _)).rows hb hR hi ht
  choose v hv hcl using fun a => (ho _ (d a).property).replace hb (hy _) (z a) (hz a)
  let A : ι → ι → α := fun i => Sum.elim x v (p.symm i)
  have ha (a : Fin k) : A (e a) = x a := by
    change A (p (.inl a)) = _
    simp [A]
  have hd (a : Fin t) : A (d a).val = v a := by
    change A (p (.inr a)) = _
    simp [A]
  refine ⟨A,?_,?_⟩
  · intro i
    obtain ⟨a|a,rfl⟩ := p.surjective i
    · change range (A (e a)) = _
      rw [ha,hx]
      rfl
    change range (A (d a).val) = _
    rw [hd,hv]
    rfl
  intro j
  let T := range fun i => A i j
  have he : range (fun a => z a j) ∪ range (fun a => x a j) ⊆ R.cl T := by
    apply union_subset
    · rintro _ ⟨a,rfl⟩
      apply R.cl_mono _ (hcl a j)
      exact singleton_subset_iff.mpr ⟨_,congrFun (hd a) j⟩
    rintro _ ⟨a,rfl⟩
    exact R.subset_cl _ ⟨_,congrFun (ha a) j⟩
  have hr := R.mono he
  rw [R.cl_rank,hs,← hR] at hr
  exact R.base_of_span ((R.max _).antisymm hr) ((range_size _).trans (hi.trans hR.symm).le)

end Rota.Delta
