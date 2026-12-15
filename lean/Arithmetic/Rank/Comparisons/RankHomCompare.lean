import Arithmetic.Rank.Comparisons.RankHomSelect
import Arithmetic.Rank.Decidability.RankStrictComplete

/-!
A threshold for the amplified lower ratio is exactly an order comparison
between binary coefficient tuples with a common square size.
-/
namespace RankHom
open RankUniversal RankUniversal.Graphs RankUniversal.Graphs.Strict
open RankLinear (Selector allLevels level delta Index Out build builds)
noncomputable section
variable {K : Type*} [Field K] {I J : Type}

def empty (I J : Type) : Selector I J := ⟨fun _ _ => none⟩
def unit (I : Type) : Selector I I := ⟨fun i j => some (i,j)⟩
abbrev Shared (I J : Type) (b t : ℕ) := (Fin b × J) ⊕ (Fin t × I)

def greater (F : Selector I J) (b t : ℕ) : Selector I (Shared I J b t) :=
  (F.copies b).direct (empty _ _)
def smaller (I J : Type) (b t : ℕ) : Selector I (Shared I J b t) :=
  (empty _ _).direct ((unit I).copies t)

variable [Fintype I] [Fintype J]

theorem bound (F : Selector I J) [Nonempty I] (b t : ℕ) :
    Order (cast K (coeff (greater F b t))) (cast K (coeff (smaller I J b t))) ↔
      (t:ℝ) ≤ b * delta (level K F) := by
  have he (n : ℕ) (X : Matrix (I × Fin n) (I × Fin n) K) :
      ((smaller I J b t).amp X).rank ≤ ((greater F b t).amp X).rank ↔
        (t:ℝ) * X.rank ≤ b * ((F.amp X).rank:ℝ) := by
    have hz (L : Type) : (empty I L).amp X = 0 := rfl
    have hu : (unit I).amp X = X := rfl
    rw [smaller,greater,Selector.direct_rank,Selector.direct_rank,
      Selector.copies_rank,Selector.copies_rank,hz,hz,hu,Matrix.rank_zero,Matrix.rank_zero,
      zero_add,add_zero]
    norm_cast
  rw [coefficients]
  have hglb : IsGLB (allLevels (level K F)) (delta (level K F)) :=
    RankRatio.glb (RankRatio.select K F)
  have hb := IsGLB.mul_left (Nat.cast_nonneg (α := ℝ) b) hglb
  constructor
  · intro h
    apply hb.2
    rintro _ ⟨_,⟨n,_,X,hx,rfl⟩,rfl⟩
    dsimp only
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact (he n X).mp (h n X)
  · intro h n X
    apply (he n X).mpr
    rcases Nat.eq_zero_or_pos X.rank with hz|hx
    · rw [hz,Nat.cast_zero,mul_zero]
      positivity
    · have hn : 0 < n := by
        have hp := hx.trans_le X.rank_le_card_width
        rw [Fintype.card_prod,Fintype.card_fin] at hp
        exact Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at hp; omega)
      have hl : (t:ℝ) ≤ b * (((F.amp X).rank:ℝ)/X.rank) :=
        h.trans (hb.1 ⟨_,⟨n,hn,X,hx,rfl⟩,rfl⟩)
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at hl
      exact hl

def target (x : Input) := x.2.2 * RankLinear.cost (Fin x.1.1) + x.2.1

abbrev Source (x : Input) := Index (Fin x.1.1)
abbrev Dest (x : Input) := Out (Fin x.1.1)
abbrev Block (x : Input) := Shared (Source x) (Dest x) x.2.2 (target x)

def upperMap (x : Input) : Selector (Source x) (Block x) :=
  greater (build (Graphs.graph x.1)) x.2.2 (target x)
def lowerMap (x : Input) : Selector (Source x) (Block x) :=
  smaller _ _ _ _

theorem graph_order (K : Type*) [Field K] (x : Input) :
    Order (cast K (coeff (upperMap x))) (cast K (coeff (lowerMap x))) ↔ ¬Below K x := by
  rw [upperMap,lowerMap,bound,(builds K _).value,target,Below,not_lt]
  push_cast
  rw [mul_add,add_le_add_iff_left]

end
end RankHom
