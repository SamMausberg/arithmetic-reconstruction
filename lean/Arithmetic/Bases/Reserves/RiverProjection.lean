import Arithmetic.Bases.Reserves.RiverPlant
import Arithmetic.Bases.Reserves.RiverWitness

/-! # Counting transfers when the batch is closed -/
noncomputable section
namespace Rota.Girth.River
open Set Matroid Module Submodule Pivot
open scoped Classical

variable {α ι V K : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype α] [Fintype ι]
    {v : α → V} {c : α → ι} {D : ι → Set α} {T W : Submodule K V}
    {A X Y : ι → ι → α} {P : ι → ι → Prop} {n d k b : ℕ}
    {i j l : ι} {U : Set ι}

abbrev original (K : Type*) [DivisionRing K] [Module K V] [FiniteDimensional K V]
    (v : α → V) : Matroid α := proj v (⊥ : Submodule K V)

lemma original_span (v : α → V) (K : Type*) [DivisionRing K] [Module K V]
    [FiniteDimensional K V] (S : Set α) (x : α) :
    x ∈ (original K v).closure S ↔ v x ∈ hull K v S := by
  rw [original,proj_closure,bot_sup_eq]

lemma original_rank (v : α → V) (K : Type*) [DivisionRing K] [Module K V]
    [FiniteDimensional K V] (S : Set α) :
    rk (original K v) S = finrank K (hull K v S) := by
  have h := proj_rank v (⊥ : Submodule K V) S
  rw [dimAt,finrank_bot,bot_sup_eq,Nat.zero_add] at h
  exact h

lemma Placed.space (h : Placed v c T D A P k) (p : Input K v c n d)
    (hk : k ≤ 2*d) : Space (original K v) P n d k := by
  refine ⟨⟨p.pos,p.big,hk⟩,p.rows,rfl,?_,?_,h.width⟩
  · rw [original_rank,p.full,finrank_top,p.dim]
  intro S hs
  rw [original,proj_indep,dimAt,finrank_bot,bot_sup_eq,Nat.zero_add]
  exact p.girth S hs

omit [Fintype α] in
lemma pins_sub {M : Matroid α} (hx : Best M c A P X) (j : ι) :
    pins A P j ⊆ col X j := by
  rintro _ ⟨i,hp,rfl⟩
  exact ⟨i,hx.fixed i j hp⟩

lemma pin_rest
    (hx : Best (original K v) c A P X) (hi : ¬ P i j) :
    pins A P j ⊆ rest X j i := by
  intro x hp
  refine ⟨pins_sub hx _ hp,?_⟩
  rintro (he : x = X i j)
  obtain ⟨l,hl,hxl⟩ := hp
  have eq : l = i := layout_inj hx.layout j ((hx.fixed l j hl).trans (hxl.trans he))
  exact hi (eq ▸ hl)

lemma Placed.escapes (h : Placed v c T D A P k)
    (p : Input K v c n d) (hk : k ≤ 2*d)
    (hx : Best (original K v) c A P X) (hj : ¬ (original K v).IsBase (col X j)) :
    ¬ T ≤ hull K v (col X j) := by
  intro he
  have hm : T ⊔ hull K v (pins A P j) ≤ hull K v (col X j) :=
    sup_le he (hull_mono v (pins_sub hx j))
  rw [proj_span (h.basis j) p.full] at hm
  have hl := (h.space p hk).rank_lt hx.layout hj
  rw [original_rank, top_unique hm,finrank_top,p.dim] at hl
  exact lt_irrefl _ hl

/-- Every exposed entry in an untouched column survives independently
modulo both the new kernel and the original projected basis there. -/
lemma Placed.sharp (h : Placed v c T D A P k)
    (p : Input K v c n d) (hk : k ≤ 2*d) (hx : Best (original K v) c A P X)
    (hw : W ≤ T) (hb : finrank K W + b = finrank K T)
    (hl : l ∉ U)
    (closed : ∀ i ∈ tests (original K v) c A P X U l, W ≤ hull K v (rest X l i)) :
    (tests (original K v) c A P X U l).ncard ≤ b := by
  let I := tests (original K v) c A P X U l
  let Z := (fun i ↦ X i l) '' I
  let L := W ⊔ hull K v (pins A P l)
  have hi : (proj v L).Indep Z := by
    apply (Matroid.indep_iff_forall_notMem_closure_diff (by simp)).mpr
    rintro _ ⟨i,hi,rfl⟩ hxcl
    have hn := (h.space p hk).test_essential hl hi
    rw [active,face,original_span] at hn
    have hnp : ¬ P i l := by
      obtain ⟨_,_,_,ho⟩ := hi
      exact ho.2.2.2
    have hsub : Z \ {X i l} ⊆ rest X l i := by
      rintro _ ⟨⟨r,_,rfl⟩,hne⟩
      exact ⟨mem_col _ _ _,hne⟩
    have hh : L ⊔ hull K v (Z \ {X i l}) ≤ hull K v (rest X l i) :=
      sup_le (sup_le (closed i hi) (hull_mono v (pin_rest hx hnp))) (hull_mono v hsub)
    exact hn (hh ((proj_closure _ _ _ _).mp hxcl))
  have hfix := proj_extend hw (h.basis l).indep
  rw [proj_indep] at hfix
  have hf := proj_base_card (h.basis l) p.full
  rw [p.dim] at hf
  have he : finrank K L = finrank K W + (pins A P l).ncard := hfix
  have hm : dimAt v L Z ≤ finrank K V := by
    unfold dimAt
    exact (Submodule.finrank_mono
      (show L ⊔ hull K v Z ≤ (⊤ : Submodule K V) from le_top)).trans_eq (finrank_top K V)
  rw [p.dim,(proj_indep _ _ _).mp hi] at hm
  have hc : Z.ncard = I.ncard := ncard_image_of_injective I (layout_inj hx.layout l)
  change I.ncard ≤ b
  omega

end Rota.Girth.River
