import Arithmetic.Rank.Comparisons.RankLoopPoint
import Arithmetic.Rank.Comparisons.RankLoopForward

/-! Every intertwiner of two encoded probes repeats a pair of vertex maps. -/
namespace RankLoop
noncomputable section
open scoped Matrix
variable {K : Type*} [Field K] {U V W Y : Type} [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V] [Fintype W] [Fintype Y] [DecidableEq W] [DecidableEq Y]

def repeatL (f : Matrix W U K) (u : U) (j : Fin 5) : Slots W Y → K :=
  point j (Sum.elim (fun w => f w u) (fun _ => 0))

def repeatR (g : Matrix Y V K) (v : V) (j : Fin 5) : Slots W Y → K :=
  point j (Sum.elim (fun _ => 0) (fun y => g y v))

def diagonal (p : Matrix W U K × Matrix Y V K) : Matrix (Slots W Y) (Slots U V) K :=
  assemble (repeatL p.1) (repeatR p.2)

def corner (M : Matrix (Slots W Y) (Slots U V) K) : Matrix W U K × Matrix Y V K :=
  (Matrix.of fun w u => M (0,.inl w) (0,.inl u),Matrix.of fun y v => M (0,.inr y) (0,.inr v))

omit [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Fintype W] [Fintype Y]
  [DecidableEq W] [DecidableEq Y] in
theorem corner_diagonal (p : Matrix W U K × Matrix Y V K) : corner (diagonal p) = p := rfl

variable {A : Fin 3 → Matrix V U K} {B : Fin 3 → Matrix Y W K}

omit [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] in
theorem valid_left {t : K} {p : Track (Slots W Y) K} {q : Fin 3 → Track (Slots W Y) K}
    (h : Valid (embed B) t p q) (b : W ⊕ Y) :
    left (fun c => p 0 (0,c)) b = t * p 0 (0,b) := by
  have he := h.2.2.2.1
  rw [valid_diagonal B h 1,embed_one,read_point_one] at he
  exact congrFun he (0,b)

theorem diagonal_corner {M : Matrix (Slots W Y) (Slots U V) K}
    (h : M ∈ Hom (embed A) (embed B)) : diagonal (corner M) = M := by
  obtain ⟨hl,hr⟩ := intertwine.mp h
  apply Matrix.ext
  rintro a ⟨j,u|v⟩
  · have he : (fun b => col M (.inl u) 0 (0,b)) =
        Sum.elim (fun w => (corner M).1 w u) (fun _ => 0) := by
      funext b
      rcases b with w|y
      · rfl
      · simpa [left] using (valid_left (hl u) (.inr y)).symm
    have hv := valid_diagonal B (hl u) j
    rw [he] at hv
    exact congrFun hv.symm a
  · have he : (fun b => col M (.inr v) 0 (0,b)) =
        Sum.elim (fun _ => 0) (fun y => (corner M).2 y v) := by
      funext b
      rcases b with w|y
      · simpa [left] using valid_left (hr v) (.inl w)
      · rfl
    have hv := valid_diagonal B (hr v) j
    rw [he] at hv
    exact congrFun hv.symm a

theorem diagonal_iff (p : Matrix W U K × Matrix Y V K) :
    diagonal p ∈ Hom (embed A) (embed B) ↔ p ∈ RankHom.Hom A B := by
  rw [intertwine,RankHom.mem_hom]
  have hre (v : V) : Valid (embed B) 0 (col (diagonal p) (.inr v)) 0 := by
    change Valid (embed B) 0 (repeatR p.2 v) 0
    simp only [Valid,repeatR,embed_zero,embed_one,shift_point_zero,shift_point,read_point_zero,
      read_point_one,read_point_tail]
    simp [left,point,applyArrow,funext_iff]
  refine ⟨?_,fun h => ⟨?_,hre⟩⟩
  · rintro ⟨hl,_⟩ i
    ext y u
    have he := (hl u).2.2.2.2 i
    change read B *ᵥ repeatL p.1 u (tail i) =
      weighted A (repeatR p.2) u i 0 at he
    rw [repeatL,read_point_tail] at he
    simpa [point,weighted,repeatR,Finset.sum_apply,applyArrow,Matrix.mul_apply,mul_comm]
      using (congrFun he (0,.inr y)).symm
  · intro u
    change Valid (embed B) 1 (repeatL p.1 u) (weighted A (repeatR p.2) u)
    refine ⟨shift_point_zero _,fun j => shift_point _ _,read_point_zero _ _,?_,?_⟩
    · rw [embed_one,repeatL,read_point_one,one_smul]
      rfl
    · intro i
      rw [embed_one,repeatL,read_point_tail]
      funext ⟨j,b⟩
      by_cases hj : j = 0
      · subst j
        rcases b with w|y
        · simp [weighted,repeatR,point,Finset.sum_apply,applyArrow]
        · simpa [point,weighted,repeatR,Finset.sum_apply,applyArrow,Matrix.mul_apply,mul_comm]
            using (Matrix.ext_iff.mpr (h i) y u).symm
      · simp [point,weighted,repeatR,Finset.sum_apply,Ne.symm hj]

def fullyFaithful (A : Fin 3 → Matrix V U K) (B : Fin 3 → Matrix Y W K) :
    Hom (embed A) (embed B) ≃ₗ[K] RankHom.Hom A B where
  toFun M := ⟨corner M.val,(diagonal_iff _).mp
    (by rw [diagonal_corner M.property]; exact M.property)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨diagonal p.val,(diagonal_iff _).mpr p.property⟩
  left_inv M := Subtype.ext (diagonal_corner M.property)
  right_inv _ := rfl

end
end RankLoop
