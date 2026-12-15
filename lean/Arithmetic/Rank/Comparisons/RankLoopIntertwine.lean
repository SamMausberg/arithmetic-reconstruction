import Arithmetic.Rank.Comparisons.RankLoopRows
namespace RankLoop
noncomputable section
open scoped Matrix
variable {K : Type*} [Field K] {U V Y : Type} [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V] [Fintype Y]

variable {A : Fin 3 → Matrix V U K} {X : Pair Y K} {M : Matrix Y (Slots U V) K}

theorem column_eq :
    M ∈ Hom (embed A) X ↔
    (∀ b : U ⊕ V, X 0 *ᵥ col M b 0 = 0) ∧
    (∀ (b : U ⊕ V) (j : Fin 4), X 0 *ᵥ col M b j.succ = col M b j.castSucc) ∧
    (∀ b : U ⊕ V, X 1 *ᵥ col M b 0 = col M b 4) ∧
    (∀ u : U, X 1 *ᵥ col M (.inl u) 1 = col M (.inl u) 0) ∧
    (∀ v : V, X 1 *ᵥ col M (.inr v) 1 = 0) ∧
    (∀ (u : U) (i : Fin 3), X 1 *ᵥ col M (.inl u) (tail i) =
      weighted A (fun v => col M (.inr v)) u i 0) ∧
    (∀ (v : V) (i : Fin 3), X 1 *ᵥ col M (.inr v) (tail i) = 0) := by
  have mul (i : Fin 2) (y : Y) (j : Fin 5) (b : U ⊕ V) :
      (X i * M) y (j,b) = (X i *ᵥ col M b j) y := rfl
  rw [mem_hom]
  constructor
  · intro h
    have g (i : Fin 2) (j : Fin 5) (b : U ⊕ V) :
        X i *ᵥ col M b j = fun y => (M * embed A i) y (j,b) := by rw [h]; rfl
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;>
      rw [g] <;> funext y <;>
      simp only [embed_zero,embed_one,shift_first,shift_tail,read_first,
        read_one_l,read_one_r,read_tail_l,read_tail_r,Pi.zero_apply] <;> rfl
  · rintro ⟨h0,hs,h4,h1,h1',ht,ht'⟩ i
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · ext y ⟨j,b⟩
      refine Fin.cases ?_ (fun k => ?_) j
      · rw [mul,h0,embed_zero,shift_first]; rfl
      · rw [mul,hs,embed_zero,shift_tail]; rfl
    · ext y ⟨j,b⟩
      rw [mul,embed_one]
      rcases slots_cases j with (rfl|rfl|⟨i,rfl⟩)
      · rw [h4,read_first]; rfl
      · cases b
        · rw [h1,read_one_l]; rfl
        · rw [h1',read_one_r]; rfl
      · cases b
        · rw [ht,read_tail_l]
        · rw [ht',read_tail_r]; rfl

theorem intertwine :
    M ∈ Hom (embed A) X ↔
    (∀ u : U, Valid X 1 (col M (.inl u)) (weighted A (fun v => col M (.inr v)) u)) ∧
    (∀ v : V, Valid X 0 (col M (.inr v)) 0) := by
  rw [column_eq]
  simp only [Valid,one_smul,zero_smul,Pi.zero_apply]
  constructor
  · rintro ⟨h0,hs,h4,h1,h1',ht,ht'⟩
    exact ⟨fun u => ⟨h0 _,hs _,h4 _,h1 _,ht _⟩,fun v => ⟨h0 _,hs _,h4 _,h1' _,ht' _⟩⟩
  · rintro ⟨h,g⟩
    refine ⟨?_,?_,?_,fun u => (h u).2.2.2.1,fun v => (g v).2.2.2.1,
      fun u => (h u).2.2.2.2,fun v => (g v).2.2.2.2⟩
    · rintro (u|v); exact (h u).1; exact (g v).1
    · rintro (u|v); exact (h u).2.1; exact (g v).2.1
    · rintro (u|v); exact (h u).2.2.1; exact (g v).2.2.1

end
end RankLoop
