import Arithmetic.Rank.Comparisons.RankHomStack
import Arithmetic.Rank.Decidability.RankStrictPrint

/-!
Universal comparison of two noncommutative polynomial matrix ranks, at
all finite square-matrix inputs. The polynomials may be rectangular and
need not have the same shape. Both programs use the same variable cap.
-/
namespace RankIneq
open RankUniversal RankUniversal.Postfix NCPoly
open LinearMap Module

abbrev Frame := ℕ × ℕ × Grid
abbrev Input := ℕ × Frame × Frame

def Holds (K : Type*) [Field K] (s : Input) :=
  ∀ (n : ℕ) (X : Fin (s.1+1) → Matrix (Fin n) (Fin n) K),
    NCPoly.rank (matrix (s.1,s.2.2)) X ≤ NCPoly.rank (matrix (s.1,s.2.1)) X

variable {K : Type*} [Field K] {U V : Type} [Fintype U] [Fintype V] [DecidableEq V]

theorem projected {W Y : Type*} [AddCommGroup W] [Module K W] [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K Y] (f : W →ₗ[K] Y) :
    ∃ g : Y →ₗ[K] W, finrank K (range (LinearMap.id - f.comp g)) +
      finrank K (range f) = finrank K Y := by
  let S := range f
  obtain ⟨p,hp,hk⟩ := RankHom.project S
  let q := p.codRestrict S (fun y => by rw [←hp]; exact ⟨y,rfl⟩)
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    f.range_rangeRestrict
  have he : f.comp (g.comp q) = p := by
    apply LinearMap.ext
    intro x
    have hh : f.rangeRestrict (g (q x)) = q x :=
      congrArg (fun h : S →ₗ[K] S => h (q x)) hg
    exact congrArg Subtype.val hh
  refine ⟨g.comp q,?_⟩
  rw [he]
  have h := finrank_range_add_finrank_ker (LinearMap.id-p)
  rw [hk] at h
  exact h

theorem complementary (B : Matrix V U K) :
    ∃ X : Matrix U V K, (1-B*X).rank + B.rank = Fintype.card V := by
  classical
  obtain ⟨g,hg⟩ := projected B.toLin'
  refine ⟨g.toMatrix',?_⟩
  have ht : (1-B*g.toMatrix').toLin' = LinearMap.id - B.toLin'.comp g := by
    rw [map_sub,Matrix.toLin'_one,Matrix.toLin'_mul,Matrix.toLin'_toMatrix']
  rw [Matrix.rank,Matrix.rank,←Matrix.toLin'_apply',←Matrix.toLin'_apply' B,ht,hg]
  simp

theorem compare (a : ℕ) (B : Matrix V U K) :
    B.rank ≤ a ↔ ∀ X : Matrix U V K, Fintype.card V ≤ a + (1-B*X).rank := by
  constructor
  · intro h X
    have hs := Graphs.Strict.rank_diff (1 : Matrix V V K) (B*X)
    rw [Matrix.rank_one] at hs
    have hl := Matrix.rank_mul_le_left B X
    omega
  · intro h
    obtain ⟨X,hX⟩ := complementary B
    have hh := h X
    omega

end RankIneq
