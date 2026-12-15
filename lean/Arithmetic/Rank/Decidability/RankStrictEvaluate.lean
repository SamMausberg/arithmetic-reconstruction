import Arithmetic.Rank.Decidability.RankStrictKronecker
import Arithmetic.Rank.Decidability.RankStrictNumeric
import Arithmetic.Rank.Decidability.RankGraphRootUpper

/-!
Effective integer polynomial evaluation in the semiring of graphs,
using a pair of graph values to retain a signed difference. Arithmetic
is exact, with no slack or dependence on the characteristic.
-/
namespace RankUniversal.Graphs.Strict
open RankGap.Graph922 RankGap.Profiles Primrec Postfix Coeff
noncomputable section

def constant (k : ℕ) : GraphInput :=
  (k,List.range k ×ˢ List.range k)

theorem constant_prim : Primrec constant :=
  Primrec.id.pair (PR.product list_range list_range)

variable (K : Type*) [Field K]

theorem constant_profile (k n : ℕ) :
    IsLeast (rankSet K (graph (constant k)) n) (k*n) := by
  have h (i j : Fin k) : ¬(graph (constant k)).Adj i j := by
    intro ht
    exact ((adjacent _ _ _).mp ht).2.1 (List.mem_product.mpr
      ⟨List.mem_range.mpr i.isLt,List.mem_range.mpr j.isLt⟩)
  have he (M : Matrix (Fin k × Fin n) (Fin k × Fin n) K)
      (hM : FitsGraph (graph (constant k)) M) : M.rank = k*n := by
    have hi : M = 1 := by
      ext ⟨i,u⟩ ⟨j,v⟩
      by_cases hij : i = j
      · subst j
        simp [hM.1,Matrix.one_apply]
      · simp [hM.2 i j hij (h i j),hij]
    rw [hi,Matrix.rank_one,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  constructor
  · obtain ⟨_,⟨M,hM,rfl⟩,_⟩ := rank_nonempty K (graph (constant k)) n
    exact ⟨M,hM,he M hM⟩
  · rintro _ ⟨M,hM,rfl⟩
    exact (he M hM).ge

theorem constant_value (k : ℕ) : val K (constant k) = k := by
  apply le_antisymm
  · simpa only [Nat.cast_one,Nat.mul_one,div_one] using
      value_le Nat.one_pos (constant_profile K k 1).1
  · apply (glb K _).2
    rintro _ ⟨n,hn,r,hr,rfl⟩
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn)]
    exact_mod_cast (constant_profile K k n).2 hr

def update (s : GraphInput) (c : Signed) (p : Pair) : Pair :=
  (join (product p.1 s) (constant c.1),join (product p.2 s) (constant c.2))

def evaluate (s : GraphInput) (l : Horner.Code) : Pair :=
  l.foldr (update s) (constant 0,constant 0)

theorem evaluate_prim : Primrec₂ evaluate := by
  have h : Primrec₂ (fun z : GraphInput × Horner.Code => fun p : Signed × Pair =>
      update z.1 p.1 p.2) := by
    exact Primrec₂.mk ((join_prim.comp
      (product_prim.comp (fst.comp (snd.comp snd)) (fst.comp fst))
      (constant_prim.comp (fst.comp (fst.comp snd)))).pair
      (join_prim.comp (product_prim.comp (snd.comp (snd.comp snd)) (fst.comp fst))
        (constant_prim.comp (snd.comp (fst.comp snd)))))
  exact (list_foldr snd (const (constant 0,constant 0)) h).to₂

theorem evaluate_value (s : GraphInput) (l : Horner.Code) :
    val K (evaluate s l).1 - val K (evaluate s l).2 = Horner.fn l (val K s) := by
  induction l with
  | nil => simp [evaluate,Horner.fn,Horner.poly]
  | cons x l ih =>
    rw [Horner.fn_cons,←ih,show evaluate s (x::l) = update s x (evaluate s l) from rfl]
    simp only [update,sum_value,product_value,constant_value,signed]
    ring

theorem evaluate_zero (s : GraphInput) (l : Horner.Code) :
    Equal K (evaluate s l) ↔ Horner.fn l (val K s) = 0 := by
  rw [←evaluate_value,sub_eq_zero]
  rfl

theorem evaluate_nonpos (s : GraphInput) (l : Horner.Code) :
    Order K (evaluate s l) ↔ Horner.fn l (val K s) ≤ 0 := by
  rw [←evaluate_value,sub_nonpos]
  rfl

end
end RankUniversal.Graphs.Strict
