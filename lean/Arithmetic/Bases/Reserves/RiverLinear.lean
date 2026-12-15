import Arithmetic.Bases.Reserves.RiverBatch

/-!
# A linear girth gap for vector bases

For n labelled bases in dimension n over any division ring, girth
at least n-d+1 suffices when n ≥ 24d. A stage selects nested sets of
labels. A batch of tests is carried out against one reference placement.
Maximality is used separately at these two finite levels.
-/
noncomputable section
namespace Rota.Girth.River
open Set Matroid Module Submodule Pivot
open scoped Classical

variable {α ι V K : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype α] [Fintype ι]
    {v : α → V} {c : α → ι} {n d : ℕ}

lemma bounded_max {r : ℕ} {p : ℕ → Prop} (h : ∃ k, p k) (hb : ∀ k, p k → k ≤ r) :
    ∃ k, p k ∧ ∀ j, p j → j ≤ k := by
  let s := (Finset.range (r+1)).filter p
  have hs (k : ℕ) (hk : p k) : k ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hb k hk)),hk⟩
  obtain ⟨k,hk⟩ := h
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image s id ⟨k,hs k hk⟩
  exact ⟨j,(Finset.mem_filter.mp hj).2,fun l hl ↦ hm l (hs l hl)⟩

theorem Input.solve (p : Input K v c n d) : Solved (original K v) c := by
  by_contra hn
  let Ready := fun k ↦ ∃ T : Submodule K V, ∃ D Q, Stage v c T D Q n d k
  have h₀ : ∃ k, Ready k := ⟨0,_,_,_,Stage.start p⟩
  obtain ⟨k,⟨T,D,Q,h⟩,hmax⟩ := bounded_max (r:=2*d) h₀ (by
    rintro _ ⟨_,_,_,hs⟩
    exact hs.short)
  obtain ⟨A,P,a⟩ := h.select.place p h.dim h.short
  obtain ⟨X,hx⟩ := exists_best (original K v) P a.layout
  obtain ⟨j,hj⟩ : ∃ j, ¬ (original K v).IsBase (col X j) := by
    by_contra! hall
    exact hn ⟨X,hx.layout,hall⟩
  let Can := fun b ↦ Nonempty (Batch v c T D Q A P X d k b)
  have h₁ : ∃ b, Can b := ⟨1,h.begin_batch p a hx hj⟩
  obtain ⟨b,⟨B⟩,hb⟩ := bounded_max (r:=2*d+1) h₁ (by
    rintro _ ⟨S⟩
    exact (Nat.le_add_left _ _).trans S.size)
  obtain ⟨D',Q',hh⟩ := B.restart h p a hx (fun hz ↦ (Nat.lt_succ_self b).not_ge (hb _ hz))
  exact (Nat.lt_add_of_pos_right B.positive).not_ge (hmax _ ⟨_,D',Q',hh⟩)

theorem labelled (p : Input K v c n d) :
    ∃ A : ι → ι → α, Layout c A ∧ ∀ j, hull K v (col A j) = ⊤ := by
  obtain ⟨A,hA,h⟩ := p.solve
  refine ⟨A,hA,fun j ↦ ?_⟩
  have hh := proj_span (h j) p.full
  rw [bot_sup_eq] at hh
  exact hh

/-- A square of n vector bases in dimension n, with the independence
hypothesis on labelled occurrences. The output lists the row permutations. -/
theorem vector_square (K : Type*) [DivisionRing K] [Module K V] [FiniteDimensional K V]
    (x : ι → ι → V) (hι : Fintype.card ι = n) (hdim : finrank K V = n)
    (hbig : 24*d ≤ n)
    (hrow : ∀ i, span K (range (x i)) = ⊤)
    (hg : ∀ S : Set (ι × ι), S.ncard ≤ n-d →
      finrank K (span K (Function.uncurry x '' S)) = S.ncard) :
    ∃ σ : ι → Equiv.Perm ι, ∀ j, span K (range fun i ↦ x i (σ i j)) = ⊤ := by
  let c : ι × ι → ι := Prod.fst
  let v := Function.uncurry x
  have labels (i : ι) : (fiber c i).ncard = n := by
    have hf : fiber c i = range (fun j : ι ↦ (i,j)) := by
      ext z
      obtain ⟨a,b⟩ := z
      simp [fiber,c,eq_comm]
    rw [hf,Set.ncard_range_of_injective (fun _ _ e ↦ congrArg Prod.snd e),
      Nat.card_eq_fintype_card,hι]
  have hh : ∃ A : ι → ι → ι × ι, Layout c A ∧ ∀ j, hull K v (col A j) = ⊤ := by
    rcases Nat.eq_zero_or_pos d with rfl|hp
    · let A : ι → ι → ι × ι := Prod.mk
      have ha : Layout c A := ⟨Function.bijective_id,fun _ _ ↦ rfl⟩
      refine ⟨A,ha,fun j ↦ ?_⟩
      have hc : (col A j).ncard = n := by
        rw [col,Set.ncard_range_of_injective (layout_inj ha j),Nat.card_eq_fintype_card,hι]
      apply Submodule.eq_of_le_of_finrank_eq le_top
      rw [finrank_top,hdim]
      exact (hg _ hc.le).trans hc
    have hr (i : ι) : hull K v (fiber c i) = ⊤ := by
      have he : v '' fiber c i = range (x i) := by
        ext y
        constructor
        · rintro ⟨⟨a,b⟩,ha,rfl⟩
          change a = i at ha
          subst a
          exact ⟨b,rfl⟩
        rintro ⟨b,rfl⟩
        exact ⟨(i,b),rfl,rfl⟩
      rw [hull,he,hrow]
    exact labelled ⟨hp,hbig,hdim,hι,labels,hr,hg⟩
  obtain ⟨A,ha,h⟩ := hh
  have hinj (i : ι) : Function.Injective fun j ↦ (A i j).2 := by
    intro j l he
    have hp : A i j = A i l := Prod.ext ((ha.2 i j).trans (ha.2 i l).symm) he
    exact congrArg Prod.snd (ha.1.1 (a₁:=(i,j)) (a₂:=(i,l)) hp)
  have hsur (i : ι) : Function.Surjective fun j ↦ (A i j).2 := by
    intro l
    obtain ⟨⟨i',j⟩,he⟩ := ha.1.2 (i,l)
    change A i' j = (i,l) at he
    have hi : i' = i := (ha.2 i' j).symm.trans (congrArg Prod.fst he)
    subst i'
    exact ⟨j,congrArg Prod.snd he⟩
  let σ (i : ι) := Equiv.ofBijective (fun j ↦ (A i j).2)
    ⟨hinj i,hsur i⟩
  refine ⟨σ,fun j ↦ ?_⟩
  have he : (range fun i ↦ x i (σ i j)) = v '' col A j := by
    rw [col,← Set.range_comp']
    congr 1
    funext i
    change x i (A i j).2 = x (A i j).1 (A i j).2
    exact congrArg (fun t ↦ x t (A i j).2) (ha.2 i j).symm
  rw [he]
  exact h j

end Rota.Girth.River
