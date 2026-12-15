import Arithmetic.Bases.FinalRow.RotaSevenOrder
import Mathlib.Tactic.FieldSimp

/-! Matrix columns and dual rows, with an independent normalization of each. -/
noncomputable section
namespace Rota.Seven
open Matrix Set
open scoped Classical

variable {K : Type*} [Field K] {I : Type*}

structure Ray (K : Type*) where
  x : Idx → K
  u : Idx → K

namespace Ray
variable (v w : Ray K) {i j k l : Idx}

def live (i : Idx) : Prop := v.x i ≠ 0 ∧ v.u i ≠ 0
def prod (j : Idx) := v.u j * w.x j
def norm (i : Idx) : Ray K := ⟨fun r => v.x r / v.x i,fun r => v.u r / v.u i⟩
def unit (i : Idx) : Prop := v.x i = 1 ∧ v.u i = 1
def agree (j : Idx) : Prop := v.x j = w.x j ∧ v.u j = w.u j
def tri (i j k : Idx) := v.prod w i + v.prod w j + v.prod w k
def total := ∑ i, v.prod w i

lemma live_iff : v.live i ↔ v.prod v i ≠ 0 := by
  simp [prod,live,and_comm]

lemma norm_live (hi : v.live i) : (v.norm i).live j ↔ v.live j := by
  simp [live,norm,hi.1,hi.2]

lemma norm_unit (hi : v.live i) : (v.norm i).unit i :=
  ⟨div_self hi.1,div_self hi.2⟩

lemma norm_prod : (v.norm i).prod (w.norm j) k = v.prod w k / (v.u i * w.x j) := by
  exact div_mul_div_comm _ _ _ _

lemma norm_tri {a b : Idx} : (v.norm a).tri (w.norm b) i j k =
    v.tri w i j k / (v.u a * w.x b) := by
  simp only [tri,norm_prod,add_div]

lemma norm_total : (v.norm i).total (w.norm j) = v.total w / (v.u i * w.x j) := by
  simp only [total,norm_prod,div_eq_mul_inv,Finset.sum_mul]

lemma live_of_unit (h : v.unit i) : v.live i := by
  simp [live,h.1,h.2]

lemma prod_one (h : v.unit i) (g : w.unit i) : v.prod w i = 1 := by
  rw [prod,h.2,g.1,one_mul]

lemma prod_comm (i : Idx) : v.prod v i * w.prod w i = v.prod w i * w.prod v i := by
  simp only [prod]
  ac_rfl

lemma unit_agree (h : v.unit i) (g : w.unit i) : v.agree w i :=
  ⟨h.1.trans g.1.symm,h.2.trans g.2.symm⟩

omit [Field K] in
lemma of_all_agree (h : ∀ i, v.agree w i) : v = w := by
  cases v; cases w
  congr
  · exact funext (fun i => (h i).1)
  exact funext (fun i => (h i).2)

lemma norm_agree (hv : v.live i) (hw : w.live i) :
    (v.norm i).agree (w.norm i) j ↔
    v.x j * w.x i = w.x j * v.x i ∧ v.u j * w.u i = w.u j * v.u i := by
  simp only [agree,norm,div_eq_div_iff hv.1 hw.1,div_eq_div_iff hv.2 hw.2]

end Ray
end Rota.Seven
