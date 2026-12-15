import Arithmetic.Bases.Types.RotaSparseNeighbor

/-!
# A symmetric exchange and its effect on a column capacity
-/
noncomputable section
namespace Rota.SparseRows
open Matroid Set Regular Partial
open scoped Classical
variable {α ι : Type*} {M : Matroid α} {c b : α → ι} {T : Set α}
  {j l : ι} {x y z : α} {t : ℕ}

lemma symmetric {C D : Set α} (hc : M.IsBase C) (hd : M.IsBase D)
    (hh : Disjoint C D) (hx : x ∈ C) :
    ∃ y ∈ D, M.IsBase (insert y (C \ {x})) ∧ M.IsBase (insert x (D \ {y})) := by
  have hg := hc.subset_ground hx
  have hcl : x ∈ M.closure D := hd.closure_eq.symm ▸ hg
  have hne := Set.disjoint_left.mp hh hx
  have hout := hc.indep.notMem_closure_diff_of_mem hx
  have hs : x ∉ M.closure (M.closure (C \ {x})) := by rwa [Matroid.closure_closure]
  obtain ⟨y,hy,hfund,ho⟩ := find_outside_circuit hd.indep hcl hne hs
  have hyc := Set.disjoint_right.mp hh hy
  have hxy : x ≠ y := fun e => hne (e.symm ▸ hy)
  refine ⟨y,hy,hc.exchange_isBase_of_indep hyc ?_,hd.exchange_isBase_of_indep hne ?_⟩
  · apply ((hc.indep.subset (Set.diff_subset (t:={x}))).insert_indep_iff_of_notMem
      (fun h => hyc h.1)).mpr
    exact ⟨hd.subset_ground hy,ho⟩
  have hu := (hd.indep.mem_fundCircuit_iff hcl hne).mp hfund
  have he : insert x D \ {y} = insert x (D \ {y}) := by ext z; simp; grind
  rwa [he] at hu

variable [DecidableEq α]

lemma column_swapped (hx : b x = j) (hy : b y ≠ j) :
    fiber (b ∘ Equiv.swap x y) j = insert y (fiber b j \ {x}) := by
  ext z
  simp only [fiber,mem_setOf_eq,Function.comp_apply,Equiv.swap_apply_def,
    mem_insert_iff,mem_diff,mem_singleton_iff]
  grind

lemma column_fixed (hx : b x ≠ j) (hy : b y ≠ j) :
    fiber (b ∘ Equiv.swap x y) j = fiber b j := by
  ext z
  simp only [fiber,mem_setOf_eq,Function.comp_apply,Equiv.swap_apply_def]
  grind

lemma basis_swap (hb : ∀ j, M.IsBase (fiber b j)) (hx : b x = j) (hl : l ≠ j) :
    ∃ y, b y = l ∧ ∀ k, M.IsBase (fiber (b ∘ Equiv.swap x y) k) := by
  have hs : Disjoint (fiber b j) (fiber b l) :=
    Set.disjoint_left.mpr (fun _ h h' => hl (Eq.trans (Eq.symm h') h))
  obtain ⟨y,hy,h₁,h₂⟩ := symmetric (hb j) (hb l) hs (show x ∈ fiber b j from hx)
  change b y = l at hy
  refine ⟨y,hy,fun k => ?_⟩
  by_cases h : k = j
  · subst k
    rw [column_swapped hx (by rwa [hy])]
    exact h₁
  by_cases h' : k = l
  · subst k
    rw [Equiv.swap_comm,column_swapped hy (by rw [hx]; exact hl.symm)]
    exact h₂
  rw [column_fixed (by rw [hx]; exact Ne.symm h) (by rw [hy]; exact Ne.symm h')]
  exact hb k

lemma load_swap [Fintype α] (hb : loadCap T b t) (hx : x ∈ part T b j)
    (hl : l ≠ j) (hc : (part T b l).ncard < 2*t+1) (hy : b y = l) :
    loadCap T (b ∘ Equiv.swap x y) t := by
  have hx' : b x = j := hx.2
  have hp (b : α → ι) (k : ι) : part T b k = T ∩ fiber b k := rfl
  intro k
  rw [hp]
  by_cases h : k = j
  · subst k
    rw [column_swapped hx' (by rwa [hy])]
    have hsub : T ∩ insert y (fiber b j \ {x}) ⊆ insert y (part T b j \ {x}) := by
      rintro z ⟨ht,hz | ⟨he,hne⟩⟩
      · exact Or.inl hz
      exact Or.inr ⟨⟨ht,he⟩,hne⟩
    exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_insert_le _ _).trans
      ((Set.ncard_diff_singleton_add_one hx).le.trans (hb _)))
  by_cases h' : k = l
  · subst k
    rw [Equiv.swap_comm,column_swapped hy (by rw [hx']; exact hl.symm)]
    have hsub : T ∩ insert x (fiber b l \ {y}) ⊆ insert x (part T b l) := by
      rintro z ⟨ht,hz | ⟨he,_⟩⟩
      · exact Or.inl hz
      exact Or.inr ⟨ht,he⟩
    exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_insert_le _ _).trans hc)
  rw [column_fixed (by rw [hx']; exact Ne.symm h) (by rw [hy]; exact Ne.symm h')]
  exact hb k

end Rota.SparseRows
