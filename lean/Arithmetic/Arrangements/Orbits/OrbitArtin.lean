import Arithmetic.Arrangements.Orbits.OrbitThickness
import Arithmetic.Arrangements.Orbits.OrbitJet
import Mathlib.Tactic.Ring

/-! The finite thickening of a point on a sliced domain. -/
noncomputable section
namespace Orbit.Slice
variable {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
  {m : Ideal R} [m.IsMaximal] {h : R}

theorem thick (hn : h ≠ 0) (hm : m ∈ (Ideal.span {h}).minimalPrimes) :
    ∃ (n : ℕ) (J : Ideal R), m^n ≤ J ∧ J ≤ m ∧
      h^2 ∈ J ∧ ∀ x, h*x ∈ J → ∃ y, x - h*y ∈ J := by
  obtain ⟨n,u,hpos,hu,ha⟩ := multiplier hm
  have hc : IsCoprime (Ideal.span {u}) m := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hnt
    have he := (show m.IsMaximal by infer_instance).eq_of_le hnt
      (le_sup_right : m ≤ Ideal.span {u} ⊔ m)
    apply hu
    rw [he]
    exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
  have he : Ideal.span {u} ⊔ m ^ n = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hc.pow_right
  obtain ⟨v,hv,w,hw,hs⟩ := Submodule.mem_sup.mp
    (show (1:R) ∈ Ideal.span {u} ⊔ m^n by rw [he]; exact Submodule.mem_top)
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hv
  let J := Ideal.span ({h^2} : Set R) ⊔ m^n
  have hj : J ≤ m := sup_le (m.span_singleton_le_iff_mem.mpr
    (m.pow_mem_of_mem (m.span_singleton_le_iff_mem.mp hm.1.2) 2 (by decide))) (Ideal.pow_le_self hpos)
  refine ⟨n,J,le_sup_right,hj,Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _)),?_⟩
  intro x hx
  obtain ⟨b,hb,c,hc,hx⟩ := Submodule.mem_sup.mp hx
  have hd : h^2 ∣ u * (h*x) := by
    rw [←hx,mul_add]
    exact dvd_add (dvd_mul_of_dvd_right (Ideal.mem_span_singleton.mp hb) _) (ha c hc)
  obtain ⟨z,hz⟩ := hd
  have hux : u*x = h*z := mul_left_cancel₀ hn (by
    calc
      _ = u * (h*x) := by ring
      _ = h^2 * z := hz
      _ = _ := by ring)
  refine ⟨a*z,Ideal.mem_sup_right ?_⟩
  have ht : x - h*(a*z) = w*x := by
    calc
      _ = (u*a+w)*x - a*(h*z) := by rw [hs]; ring
      _ = w*x := by rw [←hux]; ring
  rw [ht]
  exact (m^n).mul_mem_right _ hw

theorem finite_jet (hn : h ≠ 0) (hm : m ∈ (Ideal.span {h}).minimalPrimes) :
    ∃ (n : ℕ) (J : Ideal R), m^n ≤ J ∧ J ≤ m ∧
      ∃ D : Jet (R ⧸ J), D.h = Ideal.Quotient.mk J h := by
  obtain ⟨n,J,hq,hl,hs,hx⟩ := thick hn hm
  let φ := Ideal.Quotient.mk J
  have hh : φ h ≠ 0 := by
    intro h0
    obtain ⟨y,hy⟩ := hx 1 (by rw [mul_one]; exact Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hv := m.add_mem (hl hy) (m.mul_mem_right y (m.span_singleton_le_iff_mem.mp hm.1.2))
    rw [sub_add_cancel] at hv
    exact (show m.IsMaximal by infer_instance).isPrime.one_notMem hv
  refine ⟨n,J,hq,hl,⟨φ h,hh,?_⟩,rfl⟩
  intro a
  constructor
  · obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    intro h0
    obtain ⟨y,hy⟩ := hx x (Ideal.Quotient.eq_zero_iff_mem.mp
      (by rw [map_mul]; exact h0))
    exact ⟨φ y,by rw [←map_mul]; exact Ideal.Quotient.eq.mpr hy⟩
  · rintro ⟨b,rfl⟩
    rw [←mul_assoc,←sq,←map_pow,show φ (h^2) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hs,zero_mul]

end Orbit.Slice
