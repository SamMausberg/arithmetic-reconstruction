import Arithmetic.Rank.Comparisons.RankHomCode

/-!
An exact sequence of representations, written in bases. The auxiliary
splittings are linear at the vertices. They need not commute with the arrows.
-/
noncomputable section
namespace Virtual
open RankHom Module

variable {ι U V W Y P Q D E : Type}
  [Fintype U] [Fintype V] [Fintype W] [Fintype Y] [Fintype P] [Fintype Q]
  [Fintype D] [Fintype E]

section Ring
variable {R : Type*} [Ring R]

structure Split (U P W : Type) [Fintype U] [Fintype P] [Fintype W]
    [DecidableEq U] [DecidableEq P] [DecidableEq W] (R : Type*) [Ring R] where
  s : Matrix P U R
  l : Matrix U P R
  j : Matrix W P R
  t : Matrix P W R
  ls : l * s = 1
  jt : j * t = 1
  js : j * s = 0
  lt : l * t = 0
  total : s * l + t * j = 1

variable [DecidableEq U] [DecidableEq V] [DecidableEq W] [DecidableEq Y]
  [DecidableEq P] [DecidableEq Q]

structure Sequence (A : ι → Matrix V U R) (B : ι → Matrix Q P R)
    (C : ι → Matrix Y W R) where
  src : Split U P W R
  tgt : Split V Q Y R
  inj : ∀ i, tgt.s * A i = B i * src.s
  proj : ∀ i, tgt.j * B i = C i * src.j

end Ring

section Hom
variable {K : Type*} [Field K] [DecidableEq U] [DecidableEq V] [DecidableEq W]
  [DecidableEq Y] [DecidableEq P] [DecidableEq Q]
  {A : ι → Matrix V U K} {B : ι → Matrix Q P K} {C : ι → Matrix Y W K}
  (S : Sequence A B C) (X : ι → Matrix E D K)

def restrict : Hom B X →ₗ[K] Hom A X where
  toFun p := ⟨(p.val.1 * S.src.s, p.val.2 * S.tgt.s), fun i => by
    dsimp only
    rw [Matrix.mul_assoc, S.inj i, ← Matrix.mul_assoc, mem_hom.mp p.property i, Matrix.mul_assoc]⟩
  map_add' := by
    intro p q
    apply Subtype.ext
    apply Prod.ext <;> exact Matrix.add_mul _ _ _
  map_smul' := by
    intro a p
    apply Subtype.ext
    apply Prod.ext <;> exact Matrix.smul_mul _ _ _

omit [Fintype D] [Fintype E] in
theorem recover {H : Type} (T : Split U P W K) (f : Matrix H P K)
    (h : f * T.s = 0) : f * T.t * T.j = f := by
  have he := congrArg (fun A => f * A) T.total
  simpa only [Matrix.mul_add, ← Matrix.mul_assoc, h, Matrix.zero_mul, zero_add, Matrix.mul_one] using he

omit [Fintype E] in
theorem vanishes (p : LinearMap.ker (restrict S X)) :
    p.val.val.1 * S.src.s = 0 ∧ p.val.val.2 * S.tgt.s = 0 := by
  have he := congrArg Subtype.val (LinearMap.mem_ker.mp p.property)
  exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

def descend : LinearMap.ker (restrict S X) →ₗ[K] Hom C X where
  toFun p := ⟨(p.val.val.1 * S.src.t, p.val.val.2 * S.tgt.t), fun i => by
    dsimp only
    have h := vanishes S X p
    have ha := recover S.tgt _ h.2
    have hb := S.proj i
    rw [← Matrix.mul_one (C i), ← S.src.jt, ← Matrix.mul_assoc (C i), ← hb,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ha, mem_hom.mp p.val.property i,
      Matrix.mul_assoc]⟩
  map_add' := by
    intro p q
    apply Subtype.ext
    apply Prod.ext <;> exact Matrix.add_mul _ _ _
  map_smul' := by
    intro a p
    apply Subtype.ext
    apply Prod.ext <;> exact Matrix.smul_mul _ _ _

omit [Fintype E] in
theorem descend_injective : Function.Injective (descend S X) := by
  intro p q e
  apply Subtype.ext
  apply Subtype.ext
  have hp := vanishes S X p
  have hq := vanishes S X q
  apply Prod.ext
  · exact (recover S.src _ hp.1).symm.trans ((congrArg (fun t => t * S.src.j)
      (congrArg Prod.fst (congrArg Subtype.val e))).trans (recover S.src _ hq.1))
  · exact (recover S.tgt _ hp.2).symm.trans ((congrArg (fun t => t * S.tgt.j)
      (congrArg Prod.snd (congrArg Subtype.val e))).trans (recover S.tgt _ hq.2))

include S in
theorem hom_bound : finrank K (Hom B X) ≤ finrank K (Hom A X) + finrank K (Hom C X) := by
  rw [← (restrict S X).finrank_range_add_finrank_ker]
  exact Nat.add_le_add (LinearMap.range (restrict S X)).finrank_le
    (LinearMap.finrank_le_finrank_of_injective (descend_injective S X))

end Hom
end Virtual
