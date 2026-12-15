import Arithmetic.Bases.FinalRow.RotaGPBasic

open Matrix Module Submodule Set
open scoped Classical

noncomputable section
namespace Rota.Field5.GP

variable {K : Type*} [Field K]

/-! Five independent edge coordinates in the first block. -/

variable {m : Row → Bool → Vec K} {F : Cub → Vec K}

private lemma minor_ne (h : General m) (p : Pattern m F) :
    F (opp (vertex 0)) ⬝ᵥ m 1 false * (F (pair 1 2) ⬝ᵥ m 2 false) -
      F (opp (vertex 0)) ⬝ᵥ m 2 false * (F (pair 1 2) ⬝ᵥ m 1 false) ≠ 0 := by
  intro eq
  let D := (F (opp (vertex 0)) ⬝ᵥ m 1 false) • F (pair 1 2) -
    (F (pair 1 2) ⬝ᵥ m 1 false) • F (opp (vertex 0))
  have hd : D = 0 := by
    apply h.annihilate ![(0,false), (1,false), (2,false), (1,true), (2,true)]
      (by decide +kernel)
    intro i
    have common (i : Row) (b : Bool) (h1 : pair 1 2 i = b)
        (h2 : opp (vertex 0) i = b) : D ⬝ᵥ m i b = 0 := by
      simp [D, sub_dotProduct, smul_dotProduct, p.zero h1, p.zero h2]
    fin_cases i
    · exact common 0 false rfl rfl
    · change D ⬝ᵥ m 1 false = 0
      simp only [D, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      ring
    · change D ⬝ᵥ m 2 false = 0
      simp only [D, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      rw [mul_comm (F (pair 1 2) ⬝ᵥ m 1 false)]
      exact eq
    · exact common 1 true rfl rfl
    · exact common 2 true rfl rfl
  have hd' : D ⬝ᵥ m 3 false = 0 := by rw [hd, zero_dotProduct]
  simp only [D, sub_dotProduct, smul_dotProduct, smul_eq_mul,
    p.zero (s:=pair 1 2) (i:=3) (b:=false) rfl, mul_zero, zero_sub,
    neg_eq_zero] at hd'
  exact (mul_ne_zero
    (p.nz (s:=pair 1 2) (i:=1) (b:=false) (by decide))
    (p.nz (s:=opp (vertex 0)) (i:=3) (b:=false) (by decide))) hd'

private def five (m : Row → Bool → Vec K) (F : Cub → Vec K) : Idx → Cub → K :=
  ![edge F (m 1 false) (m 0 false), edge F (m 2 false) (m 0 false),
    edge F (m 3 false) (m 0 false), edge F (m 1 false) (m 2 false),
    edge F (m 0 true) (m 0 false)]

private lemma two_by_two {a b c d x y : K}
    (hn : a * d - b * c ≠ 0) (h : x * a + y * b = 0) (h' : x * c + y * d = 0) :
    x = 0 ∧ y = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show x * (a*d - b*c) = 0 from ?_)).resolve_right hn
    calc
      _ = (x*a+y*b)*d - (x*c+y*d)*b := by ring
      _ = 0 := by rw [h,h']; ring
  · apply (mul_eq_zero.mp (show y * (a*d - b*c) = 0 from ?_)).resolve_right hn
    calc
      _ = (x*c+y*d)*a - (x*a+y*b)*c := by ring
      _ = 0 := by rw [h,h']; ring

set_option maxHeartbeats 800000 in
private lemma five_independent (h : General m) (p : Pattern m F) :
    LinearIndependent K (five m F) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have ev (s : Cub) :
      c 0 * edge F (m 1 false) (m 0 false) s +
      c 1 * edge F (m 2 false) (m 0 false) s +
      c 2 * edge F (m 3 false) (m 0 false) s +
      c 3 * edge F (m 1 false) (m 2 false) s +
      c 4 * edge F (m 0 true) (m 0 false) s = 0 := by
    rw [Fin.sum_univ_five] at hc
    exact congrFun hc s
  have h4 : c 4 = 0 := by
    let z : Cub := fun _ ↦ false
    have d := ev z
    simp only [edge, p.zero (s:=z) (i:=0) (b:=false) rfl,
      p.zero (s:=z) (i:=1) (b:=false) rfl, p.zero (s:=z) (i:=2) (b:=false) rfl,
      p.zero (s:=z) (i:=3) (b:=false) rfl] at d
    have nz₀ := p.nz (s:=z) (i:=0) (b:=true) (by decide)
    have nz₁ := p.nz (s:=opp z) (i:=0) (b:=false) (by decide)
    simpa [nz₀, nz₁] using d
  have h2 : c 2 = 0 := by
    have d := ev (vertex 3)
    simp only [edge, p.zero (s:=vertex 3) (i:=0) (b:=false) rfl,
      p.zero (s:=vertex 3) (i:=1) (b:=false) rfl,
      p.zero (s:=vertex 3) (i:=2) (b:=false) rfl] at d
    have nz₀ := p.nz (s:=vertex 3) (i:=3) (b:=false) (by decide)
    have nz₁ := p.nz (s:=opp (vertex 3)) (i:=0) (b:=false) (by decide)
    simpa [h4, nz₀, nz₁] using d
  obtain ⟨h0,h1⟩ : c 0 = 0 ∧ c 1 = 0 := by
    apply two_by_two (minor_ne h p)
    · apply (mul_eq_zero.mp (show _ * (F (vertex 0) ⬝ᵥ m 0 false) = 0 from ?_)).resolve_right
        (p.nz (by decide))
      have d := ev (vertex 0)
      simp only [edge, p.zero (s:=vertex 0) (i:=1) (b:=false) rfl,
        p.zero (s:=vertex 0) (i:=2) (b:=false) rfl, h4, h2] at d
      rw [← neg_eq_zero, ← d]
      ring
    · apply (mul_eq_zero.mp (show _ * (F (opp (pair 1 2)) ⬝ᵥ m 0 false) = 0 from ?_)).resolve_right
        (p.nz (by decide))
      have d := ev (pair 1 2)
      simp only [edge, p.zero (s:=pair 1 2) (i:=0) (b:=false) rfl,
        p.zero (s:=opp (pair 1 2)) (i:=1) (b:=false) rfl,
        p.zero (s:=opp (pair 1 2)) (i:=2) (b:=false) rfl, h4, h2] at d
      rw [← d]
      ring
  have h3 : c 3 = 0 := by
    have d := ev (vertex 1)
    simp only [edge, p.zero (s:=vertex 1) (i:=2) (b:=false) rfl] at d
    have nz₀ := p.nz (s:=vertex 1) (i:=1) (b:=false) (by decide)
    have nz₁ := p.nz (s:=opp (vertex 1)) (i:=2) (b:=false) (by decide)
    simpa [h0,h1,h2,h4,nz₀,nz₁] using d
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

lemma first_bound (h : General m) (p : Pattern m F) :
    5 ≤ finrank K (edges F 0) := by
  have hle : span K (range (five m F)) ≤ edges F 0 := by
    apply span_le.2
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> exact edge_mem F _ _
  have := Submodule.finrank_mono hle
  rwa [finrank_span_eq_card (five_independent h p), Fintype.card_fin] at this

end Rota.Field5.GP
