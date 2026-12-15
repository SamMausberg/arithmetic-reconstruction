import Arithmetic.Rank.Comparisons.RankModForward

/-! Reflection holds already for tests satisfying the two group relations. -/
namespace RankMod
open RankLoop Module
variable {K : Type*} [Field K] {D Y : Type} [Fintype D] [Fintype Y]
  [DecidableEq D] [DecidableEq Y]

def proj : Matrix Y (Triple Y) K := line 1 0 0

theorem proj_inj : (proj : Matrix Y (Triple Y) K) * (inj : Matrix (Triple Y) Y K) = 1 := by
  simp [proj,inj,col,line,Matrix.fromCols_mul_fromRows]

theorem leading (X : Pair Y K) : inj * (proj * lead (encode X)) = lead (encode X) := by
  rw [lead_encode,proj,line_mul,inj,col_mul]
  simp [box,line,col]

theorem negative (X : Pair Y K) :
    encode X 1 * inj = -(inj : Matrix (Triple Y) Y K) := by
  rw [encode_one,flip,inj,mul_col]
  simp
  ext (i|i|i) j <;> simp [col]

theorem fixed {A : Pair D K} (ha : IsUnit (1 + A 0)) {X : Pair Y K}
    (F : Hom (encode A) (encode X)) :
    inj * (proj * first F.val) = first F.val := by
  obtain ⟨L,hL⟩ := ha
  have he : first F.val * (1 + A 0) = lead (encode X) * first F.val := by
    rw [Matrix.mul_add,Matrix.mul_one,(first_mem A (encode X) F).2.2 0,
      unpack_zero,Matrix.sub_mul,Matrix.one_mul,add_sub_cancel]
  have hv : first F.val = lead (encode X) * (first F.val * (↑L⁻¹ : Matrix D D K)) := by
    rw [←Matrix.mul_assoc,←he,←hL,Matrix.mul_assoc,show (↑L * (↑L⁻¹ : Matrix D D K)) = 1 from L.val_inv,Matrix.mul_one]
  conv_lhs =>
    rw [hv,←Matrix.mul_assoc proj,←Matrix.mul_assoc,leading]
  exact hv.symm

def fullCut (A : Pair D K) (ha : IsUnit (1 + A 0)) {n : ℕ}
    (X : Pair (Fin n) K) : Cut A (encode X) n where
  J := inj
  C := proj
  W := X
  left := proj_inj
  fix := fixed ha
  cube := by rw [(modular X).1,Matrix.one_mul]
  negative := negative X
  map := inj_intertwine X

theorem fully_faithful (A : Pair D K) (ha : IsUnit (1+A 0)) {n : ℕ}
    (X : Pair (Fin n) K) :
    finrank K (Hom (encode A) (encode X)) = finrank K (Hom A X) := by
  let c := fullCut A ha X
  exact le_antisymm (LinearMap.finrank_le_finrank_of_injective c.restrict_inj)
    (LinearMap.finrank_le_finrank_of_injective (c.include_inj A))

def GroupOrder (A B : Pair D K) : Prop :=
  ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (X : Pair Y K), Modular X →
    finrank K (Hom A X) ≤ finrank K (Hom B X)

theorem reflection (A B : Pair D K) (ha : IsUnit (1+A 0)) (hb : IsUnit (1+B 0)) :
    GroupOrder (encode A) (encode B) ↔ Order A B := by
  constructor
  · intro h n X
    rw [← fully_faithful A ha X,← fully_faithful B hb X]
    exact h _ _ (modular X)
  · intro h _ _ _ X _
    exact general (forward h) X

theorem order (A B : Pair D K) (ha : IsUnit (1+A 0)) (hb : IsUnit (1+B 0)) :
    Order (encode A) (encode B) ↔ Order A B := by
  refine ⟨fun h => (reflection _ _ ha hb).mp ?_,forward⟩
  exact fun _ _ _ X _ => general h X

theorem combined {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (A B : Fin 3 → Matrix V U K) :
    GroupOrder (encode (embed A)) (encode (embed B)) ↔ RankHom.Order A B :=
  (reflection _ _ (unit_embed A) (unit_embed B)).trans (RankLoop.order A B)

end RankMod
