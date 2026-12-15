import Arithmetic.Bases.FinalRow.RotaSevenRayBasis

/-! The columns and inverse rows restricted to a common triple are a
resolution of the identity. Failure on all usable triples forces them
into paired primal and dual lines. -/
noncomputable section
namespace Rota.Seven
open Matrix Set
open scoped Classical

variable {K : Type*} [Field K] {I : Type*}

variable {A B C : Mat K} {p q : Perm} {i j k : Tri}

structure Slice (K : Type*) [Field K] where
  x : Idx → Vec K
  u : Idx → Vec K
  total : ∀ z, (∑ a, (u a ⬝ᵥ z) • x a) = z

def rows (x : Idx → Vec K) (p : Tri → Idx) : Mat K := Matrix.of (x ∘ p)

namespace Slice
variable (X Y : Slice K) {s t : Tri → Idx}

def ready (s : Tri → Idx) := (rows X.u s).det ≠ 0

def basis (s : Tri → Idx) := X.ready s ∧ (rows X.x s).det ≠ 0

def Stuck : Prop := ∀ s t, X.ready s → Y.ready t → Bad (rows X.x s) (rows Y.x t)

lemma Stuck.flip (h : X.Stuck Y) : Y.Stuck X :=
  fun s t hs ht => (h t s ht hs).swap

omit [Field K] in
lemma replace_rows (x : Idx → Vec K) (s : Tri → Idx) (i : Tri) (a : Idx) :
    rows x (Function.update s i a) = (rows x s).updateRow i (x a) := by
  ext j k
  by_cases h : j = i
  · subst j; simp [rows]
  simp [rows,Function.update_of_ne h,Matrix.updateRow_ne h]

lemma ready_update (hs : X.ready s) (a : Idx) (i : Tri)
    (hi : X.u a ⬝ᵥ dual (rows X.u s) i ≠ 0) : X.ready (Function.update s i a) := by
  let M := rows X.u s
  let c := X.u a ᵥ* M⁻¹
  have he : ∑ k, c k • M k = X.u a := by
    rw [← Matrix.vecMul_eq_sum]
    unfold c
    rw [vecMul_vecMul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hs),vecMul_one]
  unfold ready
  rw [replace_rows]
  change (M.updateRow i _).det ≠ 0
  rw [← he,det_updateRow_sum]
  exact mul_ne_zero hi hs

lemma line (h : X.Stuck Y) (hs : X.basis s) (ht : Y.basis t)
    (a : Idx) (i : Tri) (hi : X.u a ⬝ᵥ dual (rows X.u s) i ≠ 0) :
    ∃ c : K, X.x a = c • rows X.x s i := by
  have ha := h s t hs.1 ht.1
  have hb := h _ t (X.ready_update hs.1 a i hi) ht.1
  rw [replace_rows] at hb
  have he := ha.restrict hb hs.2 ht.2 i (fun _ hj => Matrix.updateRow_ne hj)
  rwa [Matrix.updateRow_self] at he

lemma inverse_line (h : X.Stuck Y) (hs : X.basis s) (ht : Y.basis t) (i : Tri) :
    ∃ c : K, dual (rows X.u s) i = c • rows X.x s i ∧ c ≠ 0 := by
  let z := dual (rows X.u s) i
  have hb (a : Idx) : ∃ d : K, (X.u a ⬝ᵥ z) • X.x a = d • rows X.x s i := by
    by_cases ha : X.u a ⬝ᵥ z = 0
    · exact ⟨0,by rw [ha,zero_smul,zero_smul]⟩
    obtain ⟨d,hd⟩ := X.line Y h hs ht a i ha
    exact ⟨(X.u a ⬝ᵥ z)*d,by rw [hd,smul_smul]⟩
  choose d hd using hb
  have he := (X.total z).symm
  simp_rw [hd] at he
  rw [← Finset.sum_smul] at he
  refine ⟨_,he,?_⟩
  intro hc
  exact dual_ne hs.1 i (he.trans (by rw [hc,zero_smul]))

theorem paired (h : X.Stuck Y) (hs : X.basis s) (ht : Y.basis t)
    (a : Idx) (hx : X.x a ≠ 0) (hu : X.u a ≠ 0) :
    Member (rows X.x s) (X.x a) (X.u a) := by
  apply member_of_lines hs.2 hx hu
  intro i hi
  obtain ⟨c,hc,hn⟩ := X.inverse_line Y h hs ht i
  apply X.line Y h hs ht
  rw [hc,dotProduct_smul,smul_eq_mul,dotProduct_comm]
  exact mul_ne_zero hn hi

end Slice
end Rota.Seven
