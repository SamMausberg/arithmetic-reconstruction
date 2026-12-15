import Arithmetic.Bases.FinalRow.RotaSevenOrder

/-! Mutual general position forces a total order on each triple. -/
noncomputable section
namespace Rota.Seven.Data
variable {K : Type*} [Field K] {I : Type*}
variable (X Y : Data I K) {i j k l : I}

lemma vanish (h : ¬X.lt i j) (hij : i ≠ j) : X.a i j = 0 ∧ X.b i j = 0 :=
  ⟨by by_contra ha; exact h ⟨hij,Or.inl ha⟩,by by_contra hb; exact h ⟨hij,Or.inr hb⟩⟩

lemma comparable (h : X.Mixed Y) (g : Y.Mixed X)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : X.lt i j ∨ X.lt j i := by
  by_contra! H
  have hz := X.vanish H.1 hij
  have hz' := X.vanish H.2 hij.symm
  by_cases hi : ¬ X.lt i k ∧ ¬ X.lt j k
  · have he := h i j k hij hik hjk
    have he' := h j i k hij.symm hjk hik
    rw [hz.2,(X.vanish hi.1 hik).2,zero_mul,add_zero,add_zero] at he
    rw [hz'.2,(X.vanish hi.2 hjk).2,zero_mul,add_zero,add_zero] at he'
    exact Y.no_two hik hjk ⟨hij,Or.inl he⟩ ⟨hij.symm,Or.inl he'⟩
  push Not at hi
  have nh : ¬ X.lt k i := by
    intro hc
    have hni : ¬ X.lt i k := fun h' => X.no_two hij hjk.symm h' hc
    exact H.2 (X.chain (hi hni) hc hij.symm).2.2
  have nh' : ¬ X.lt k j := by
    intro hc
    have hni : ¬ X.lt i k := fun h' => H.1 (X.chain h' hc hij).2.2
    exact X.no_two hij.symm hik.symm (hi hni) hc
  have he := g i j k hij hik hjk
  have he' := g j i k hij.symm hjk hik
  rw [hz.1,(X.vanish nh' hjk.symm).1,mul_zero,zero_add,add_zero] at he
  rw [hz'.1,(X.vanish nh hik.symm).1,mul_zero,zero_add,add_zero] at he'
  exact Y.no_two hik hjk ⟨hij,Or.inr he⟩ ⟨hij.symm,Or.inr he'⟩

lemma insert_middle (h : X.lt i j) (g : X.lt j k) (hik : i ≠ k)
    (hil : i ≠ l) (hkl : k ≠ l) : X.lt i l ∧ X.lt l k := by
  have he := X.chain h g hik
  have eq := (X.eqn i k j hik h.1 g.1.symm).trans (X.eqn i k l hik hil hkl).symm
  have hh : X.b i l * X.a l k ≠ 0 := by
    rw [← add_left_cancel eq]
    exact mul_ne_zero he.1 he.2.1
  exact ⟨⟨hil,Or.inr (left_ne_zero_of_mul hh)⟩,hkl.symm,Or.inl (right_ne_zero_of_mul hh)⟩

lemma no_middle (h : X.Mixed Y) (g : Y.Mixed X)
    (h₁ : X.lt i j) (h₂ : X.lt j k) (hik : i ≠ k)
    (hil : i ≠ l) (hjl : j ≠ l) (hkl : k ≠ l) : False := by
  rcases X.comparable Y h g hjl h₁.1.symm hil.symm with he | he
  · have hem := X.insert_middle h₁ h₂ hik hil hkl
    have hm := X.insert_middle h₁ he hil hik hkl.symm
    exact X.no_two hjl.symm h₂.1.symm hem.2 hm.2
  have hem := X.insert_middle h₁ h₂ hik hil hkl
  have hm := X.insert_middle he h₂ hkl.symm hil.symm hik.symm
  exact X.no_two hik hkl.symm hem.1 hm.1

theorem impossible (h : X.Mixed Y) (g : Y.Mixed X)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) : False := by
  have h1 : ¬(X.lt i j ∧ X.lt j k) :=
    fun hh => X.no_middle Y h g hh.1 hh.2 hik hil hjl hkl
  have h2 : ¬(X.lt i j ∧ X.lt k i) :=
    fun hh => X.no_middle Y h g hh.2 hh.1 hjk.symm hkl hil hjl
  have h3 : ¬(X.lt i k ∧ X.lt k j) :=
    fun hh => X.no_middle Y h g hh.1 hh.2 hij hil hkl hjl
  have h4 : ¬(X.lt i k ∧ X.lt j i) :=
    fun hh => X.no_middle Y h g hh.2 hh.1 hjk hjl hil hkl
  have h5 : ¬(X.lt j k ∧ X.lt k i) :=
    fun hh => X.no_middle Y h g hh.1 hh.2 hij.symm hjl hkl hil
  have h6 : ¬(X.lt k j ∧ X.lt j i) :=
    fun hh => X.no_middle Y h g hh.1 hh.2 hik.symm hkl hjl hil
  have e1 := X.comparable Y h g hij hik hjk
  have e2 := X.comparable Y h g hik hij hjk.symm
  have e3 := X.comparable Y h g hjk hij.symm hik.symm
  tauto

end Rota.Seven.Data
