import Arithmetic.Bases.Prefix.DeltaMatch

/-! Fill the two exceptional rows in the last two or three columns. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α ι : Type*} {h m δ : ℕ} {F : ℕ → Set α}
  {O : ZMod m → Set α} {z : ZMod m} {X Y A : Set α}

namespace Rank
variable (R : Rank α)

/-- A prescribed pairing, with the two columns in a fixed order. -/
lemma Paired.arrange (hp : R.Paired X Y) :
    ∃ x y : Fin 2 → α, range x = X ∧ range y = Y ∧ ∀ j, R {x j,y j} = 2 := by
  obtain ⟨a,b,u,v,rfl,rfl,_,_,ha,hb⟩ := hp
  let pick (s t : α) (j : Fin 2) := if j = 0 then s else t
  have hh (s t : α) : range (pick s t) = {s,t} := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      by_cases hj : j = 0 <;> simp [pick,hj]
    · rintro (hx | hx)
      · exact ⟨0,by simp [pick,hx]⟩
      · exact ⟨1,by simp [pick,mem_singleton_iff.mp hx]⟩
  refine ⟨pick a b,pick u v,hh _ _,hh _ _,?_⟩
  intro j
  by_cases hj : j = 0
  · simpa [pick,hj] using ha
  · simpa [pick,hj] using hb

/-- Reorder a rank-three arrangement using the labels of the first row. -/
lemma Three.arrange {f : ι → α} (ht : R.Three (range f) X Y) (hr : R (range f) = 3) :
    ∃ x y : ι → α, range x = X ∧ range y = Y ∧ ∀ j, R {f j,x j,y j} = 3 := by
  classical
  obtain ⟨a,b,c,x,y,z,u,v,w,hf,rfl,rfl,ha,hb,hc⟩ := ht
  have ht' : R.Tri a b c := by rw [hf] at hr; exact hr
  have hba := (R.ind_pair_ne ht'.fst).symm
  have hca := (R.ind_pair_ne ht'.right.fst).symm
  have hcb := (R.ind_pair_ne ht'.snd).symm
  let pick (s t r : α) (d : α) := if d = a then s else if d = b then t else r
  have hh (s t r : α) : range (pick s t r ∘ f) = {s,t,r} := by
    rw [range_comp,hf,image_insert_eq,image_pair]
    simp [pick,hba,hca,hcb]
  refine ⟨pick x y z ∘ f,pick u v w ∘ f,hh _ _ _,hh _ _ _,?_⟩
  intro j
  have hj : f j ∈ ({a,b,c} : Set α) := by rw [← hf]; exact mem_range_self _
  simp only [mem_insert_iff,mem_singleton_iff] at hj
  rcases hj with hj | hj | hj
  · simpa [pick,hj] using ha
  · simpa [pick,hj,hba] using hb
  · simpa [pick,hj,hca,hcb] using hc

end Rank

namespace Colouring
variable [Finite α] {R : Rank α} {P : Packets R F h δ O} {S : Schedule h m}
  (C : Colouring P S z)

/-- A spanning set in the final quotient completes the lower pairs. -/
lemma spans (j : Fin (2+δ)) (x y : α) (hs : A ⊆ range (C.val j) ∪ {x,y})
    (ha : R.over (F h) A = 2+δ) :
    R (range (C.val j) ∪ {x,y}) = R univ := by
  have hh := R.over_add (F h) A
  have hr := P.frame.rank h (Nat.le_succ _)
  have hn := P.frame.total
  exact Frame.spans_of_prefix
    ((R.cl_sub_iff _ _).mp ((C.lower j).trans (R.cl_mono subset_union_left))) hs (by omega)

/-- Terminal exceptional labels in the order needed by the colouring. -/
theorem fill (ht : (R.over (F h)).Tail δ X Y) :
    ∃ x y : Fin (2+δ) → α, range x = X ∧ range y = Y ∧
      ∀ j, R (range (C.val j) ∪ {x j,y j}) = R univ := by
  have hd := P.frame.delta
  rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl
  · obtain ⟨x,y,hx,hy,hh⟩ := (ht.1 rfl).arrange _
    exact ⟨x,y,hx,hy,fun j ↦ C.spans j (x j) (y j) subset_union_right (hh j)⟩
  obtain ⟨f,hf,hh⟩ := C.top_labels rfl
  have hZ : (R.over (F h)).Base (range f) := by rw [hf]; exact P.top_base z
  have hn : R.over (F h) univ = 3 := by
    have hr := P.frame.level_rank (s := h) (by omega)
    omega
  have h₃ := (R.over (F h)).rank_three hn hZ (ht.2 rfl).1 (ht.2 rfl).2
  obtain ⟨x,y,hx,hy,hj⟩ := h₃.arrange _ (hZ.1.trans hn)
  refine ⟨x,y,hx,hy,fun j ↦ C.spans j (x j) (y j) ?_ (hj j)⟩
  exact insert_subset_iff.mpr ⟨Or.inl (hh j),subset_union_right⟩

end Colouring
end Rota.Delta
