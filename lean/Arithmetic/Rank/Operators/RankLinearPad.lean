import Arithmetic.Rank.Operators.RankLinearMap

/-! Zero padding preserves both ranks, including at any larger amplification. -/
namespace RankLinear
open RankUniversal.Postfix NCPoly
variable {I J β γ R C R' C' K : Type*} [Field K]

def cut (X : Matrix R C K) (f : R' → Option R) (g : C' → Option C) :
    Matrix R' C' K := Matrix.of fun u v =>
  (f u).elim 0 fun i => (g v).elim 0 fun j => X i j

theorem cut_rank [Fintype R] [Fintype C] [Fintype C']
    (X : Matrix R C K) (f : R' → Option R) (g : C' → Option C) :
    (cut X f g).rank ≤ X.rank := by
  obtain ⟨A,B,h⟩ := rank_factors X
  have he : cut X f g = cut A f some * cut B some g := by
    ext i j
    rw [Matrix.mul_apply]
    cases hf : f i <;> cases hg : g j <;> simp [cut,hf,hg]
    rename_i r c
    exact congrArg (fun M : Matrix R C K => M r c) h
  exact rank_of_factor he

theorem cut_exact [Fintype R] [Fintype C] [Fintype R'] [Fintype C']
    (X : Matrix R C K) (f : R' → Option R) (g : C' → Option C)
    (a : R → R') (b : C → C') (ha : ∀ i, f (a i) = some i)
    (hb : ∀ j, g (b j) = some j) : (cut X f g).rank = X.rank := by
  have he : (cut X f g).submatrix a b = X := by
    ext i j
    simp [cut,ha,hb]
  have h := sampled_le (cut X f g) a b
  rw [he] at h
  exact le_antisymm (cut_rank _ _ _) h

namespace Selector

def expand (f : γ → Option β) : I × γ → Option (I × β) :=
  fun p => (f p.2).map fun u => (p.1,u)

theorem amp_cut (F : Selector I J) (X : Matrix (I × β) (I × β) K)
    (f : γ → Option β) :
    F.amp (cut X (expand f) (expand f)) = cut (F.amp X) (expand f) (expand f) := by
  ext ⟨i,u⟩ ⟨j,v⟩
  cases hu : f u <;> cases hv : f v <;> cases hp : F.pick i j <;>
    simp [amp,cut,expand,hu,hv,hp]

theorem lift_ranks [Fintype I] [Fintype J] {r N : ℕ} (F : Selector I J)
    (X : Matrix (I × Fin r) (I × Fin r) K) (h : r ≤ N) :
    ∃ Y : Matrix (I × Fin N) (I × Fin N) K, Y.rank = X.rank ∧
      (F.amp Y).rank = (F.amp X).rank := by
  let f (i : Fin N) : Option (Fin r) := if hi : i.val < r then some ⟨_,hi⟩ else none
  refine ⟨cut X (expand f) (expand f),?_,?_⟩
  · apply cut_exact _ _ _ (fun p => (p.1,p.2.castLE h)) (fun p => (p.1,p.2.castLE h)) <;>
      intro p <;> simp [expand,f]
  · rw [amp_cut]
    apply cut_exact _ _ _ (fun p => (p.1,p.2.castLE h)) (fun p => (p.1,p.2.castLE h)) <;>
      intro p <;> simp [expand,f]

end Selector
end RankLinear
