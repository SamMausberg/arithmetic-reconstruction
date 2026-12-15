import Arithmetic.Bases.FinalRow.RotaSevenMatching
import Arithmetic.Bases.FinalRow.RotaSevenChain

/-! Assembly of the seven-coordinate contradiction. -/
noncomputable section
namespace Rota.Seven
open Matrix Set
open scoped Classical

variable {K : Type*} [Field K] {I : Type*}

namespace Table
variable (X Y : Table K) {S : Set Idx}

def chosen (i : Idx) := X.vec (X.covers i).choose
def coord (i : Idx) := (X.chosen i).norm i

lemma chosen_live (i : Idx) : (X.chosen i).live i := (X.covers i).choose_spec

lemma normalized (i : Idx) : (X.coord i).unit i :=
  (X.chosen i).norm_unit (X.chosen_live i)

def Orthogonal : Prop :=
  ∀ a b i j k, i ≠ j → i ≠ k → j ≠ k → (X.vec a).live i → (X.vec b).live j →
    ¬(X.vec b).live i → (X.vec a).tri (X.vec b) i j k = 0

def Cross : Prop :=
  ∀ a b i j k, i ≠ j → i ≠ k → j ≠ k → (X.vec a).live i → (Y.vec b).live j →
    (X.vec a).tri (Y.vec b) i j k ≠ 0

lemma off (hs : InjOn X.name S) {i j : S} (hij : i ≠ j) : ¬ (X.chosen j).live i := by
  intro he
  exact hij (Subtype.ext (hs i.property j.property
    ((X.name_eq (a := (X.covers j.val).choose) he).trans (X.name_eq (X.chosen_live j)).symm)))

lemma tri_eq (i j k : Idx) :
    (X.coord i).tri (Y.coord j) i j k =
      (Y.coord j).x i + (X.coord i).u j + (X.coord i).u k * (Y.coord j).x k := by
  simp only [Ray.tri,Ray.prod,(X.normalized i).2,(Y.normalized j).1,mul_one,one_mul]

def system (h : X.Orthogonal) (hs : InjOn X.name S) : Data S K where
  a i j := (X.coord j).x i
  b i j := (X.coord i).u j
  diag i j hij := by
    have hn := X.off hs hij
    have ht : ¬ (X.coord j).live i :=
      fun hh => hn (((X.chosen j).norm_live (X.chosen_live j)).mp hh)
    rw [mul_comm]
    by_contra he
    exact ht ((X.coord j).live_iff.mpr he)
  eqn i j k hij hik hjk := by
    rw [← tri_eq]
    have hh : (X.chosen i).tri (X.chosen j) i j k = 0 :=
      h _ _ i j k (fun e => hij (Subtype.ext e)) (fun e => hik (Subtype.ext e))
        (fun e => hjk (Subtype.ext e)) (X.chosen_live i) (X.chosen_live j) (X.off hs hij)
    rw [coord,coord,Ray.norm_tri,hh,zero_div]

lemma system_mixed (h : X.Cross Y) {hx : X.Orthogonal} {hy : Y.Orthogonal}
    {hs : InjOn X.name S} {ht : InjOn Y.name S} :
    (X.system hx hs).Mixed (Y.system hy ht) := by
  intro i j k hij hik hjk
  change (Y.coord j).x i + (X.coord i).u j + (X.coord i).u k * (Y.coord j).x k ≠ 0
  rw [← tri_eq]
  have hh : (X.chosen i).tri (Y.chosen j) i j k ≠ 0 :=
    h _ _ i j k (fun e => hij (Subtype.ext e)) (fun e => hik (Subtype.ext e))
      (fun e => hjk (Subtype.ext e)) (X.chosen_live i) (Y.chosen_live j)
  rw [coord,coord,Ray.norm_tri]
  exact div_ne_zero hh (mul_ne_zero (X.chosen_live i).2 (Y.chosen_live j).1)

lemma four : ∃ S : Set Idx, 4 ≤ S.ncard ∧ InjOn X.name S ∧ InjOn Y.name S := by
  obtain ⟨c,hc⟩ := color_two X.bound Y.bound
  have ht := total_deg c
  rw [Fin.sum_univ_two,Fintype.card_fin] at ht
  have he : ∃ a, 4 ≤ deg c a := by
    by_cases h : 4 ≤ deg c 0
    · exact ⟨0,h⟩
    exact ⟨1,by omega⟩
  obtain ⟨a,ha⟩ := he
  refine ⟨{i | c i = a},ha,?_,?_⟩
  · intro i hi j hj hij
    by_contra hn
    exact (hc i j ((show c i = a from hi).trans (Eq.symm hj)) hn).1 hij
  intro i hi j hj hij
  by_contra hn
  exact (hc i j ((show c i = a from hi).trans (Eq.symm hj)) hn).2 hij

theorem impossible (hx : X.Orthogonal) (hy : Y.Orthogonal)
    (h : X.Cross Y) (g : Y.Cross X) : False := by
  obtain ⟨S,hs,h1,h2⟩ := X.four Y
  have ht : Fintype.card (Fin 4) ≤ Fintype.card S := by
    rwa [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  let e : Fin 4 ↪ S := Nonempty.some (Function.Embedding.nonempty_of_card_le ht)
  exact (X.system hx h1).impossible (Y.system hy h2) (X.system_mixed Y h) (Y.system_mixed X g)
    (e.injective.ne (by decide : (0 : Fin 4) ≠ 1))
    (e.injective.ne (by decide : (0 : Fin 4) ≠ 2))
    (e.injective.ne (by decide : (0 : Fin 4) ≠ 3))
    (e.injective.ne (by decide : (1 : Fin 4) ≠ 2))
    (e.injective.ne (by decide : (1 : Fin 4) ≠ 3))
    (e.injective.ne (by decide : (2 : Fin 4) ≠ 3))

end Table
end Rota.Seven
