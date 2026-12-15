import Arithmetic.Readers.StorageGrow

/-!
The six-edge construction, written once for any six incidence subspaces.
Endpoint hypotheses only concern joins among the three incident kernels.
-/
noncomputable section
namespace ExactStorage

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {H A B D E P Q R X Y Z : Submodule K V}

structure Trio (H P Q R : Submodule K V) : Prop where
  pq : P ⊔ Q = H
  pr : P ⊔ R = H
  qr : Q ⊔ R = H

structure Grown (H P P' : Submodule K V) (u : ℕ) : Prop where
  lo : P ≤ P'
  hi : P' ≤ H
  size : rd P' = rd P + u

lemma join_grows {P' Q' : Submodule K V} (h : P ⊔ Q = H)
    (p : P ≤ P') (q : Q ≤ Q') (hp : P' ≤ H) (hq : Q' ≤ H) : P' ⊔ Q' = H :=
  le_antisymm (sup_le hp hq) (h.ge.trans (sup_le_sup p q))

lemma gap_done {P' Q' R' : Submodule K V} (u v w : ℕ)
    (hu : gap H P' Q R = max 0 (gap H P Q R - u))
    (hv : gap H Q' P' R = max 0 (gap H Q P' R - v))
    (hw : gap H R' Q' P' = max 0 (gap H R Q' P' - w))
    (bound : gap H P Q R ≤ (u : ℝ)+v+w) :
    gap H P' Q' R' = 0 := by
  rw [gap13 H P' Q' R',hw,gap13 H R Q' P',gap12 H P' Q' R,hv,
    gap12 H Q P' R,hu]
  apply max_eq_left
  rw [sub_nonpos,max_le_iff,sub_le_iff_le_add,max_le_iff]
  exact ⟨by positivity,by positivity,by linarith only [bound]⟩

variable [FiniteDimensional K V]

theorem six_enlarge (a : Trio H P Q R) (b : Trio H P X Y)
    (d : Trio H Q X Z) (e : Trio H R Y Z)
    (u v w x y z : ℕ)
    (hu : rd P + u ≤ rd H) (hv : rd Q + v ≤ rd H) (hw : rd R + w ≤ rd H)
    (hx : rd X + x ≤ rd H) (hy : rd Y + y ≤ rd H) (hz : rd Z + z ≤ rd H)
    (ha : gap H P Q R ≤ (u : ℝ)+v+w) (hb : gap H P X Y ≤ (u : ℝ)+x+y)
    (hd : gap H Q X Z ≤ (v : ℝ)+x+z) (he : gap H R Y Z ≤ (w : ℝ)+y+z) :
    ∃ P' Q' R' X' Y' Z' : Submodule K V,
      Grown H P P' u ∧ Grown H Q Q' v ∧ Grown H R R' w ∧
      Grown H X X' x ∧ Grown H Y Y' y ∧ Grown H Z Z' z ∧
      gap H P' Q' R' = 0 ∧ gap H P' X' Y' = 0 ∧
      gap H Q' X' Z' = 0 ∧ gap H R' Y' Z' = 0 := by
  have pH : P ≤ H := le_sup_left.trans a.pq.le
  have qH : Q ≤ H := le_sup_right.trans a.pq.le
  have rH : R ≤ H := le_sup_right.trans a.pr.le
  have xH : X ≤ H := le_sup_right.trans b.pq.le
  have yH : Y ≤ H := le_sup_right.trans b.pr.le
  have zH : Z ≤ H := le_sup_right.trans d.pr.le
  obtain ⟨P',pl,ph,pn,a1,b1⟩ := enlarge pH a.qr b.qr u hu
  obtain ⟨Q',ql,qh,qn,a2,d1⟩ :=
    enlarge qH (join_grows a.pr pl le_rfl ph rH) d.qr v hv
  obtain ⟨R',rl,rh,rn,a3,e1⟩ :=
    enlarge rH ((sup_comm Q' P').trans (join_grows a.pq pl ql ph qh)) e.qr w hw
  obtain ⟨X',xl,xh,xn,b2,d2⟩ :=
    enlarge xH (join_grows b.pr pl le_rfl ph yH) (join_grows d.pr ql le_rfl qh zH) x hx
  obtain ⟨Y',yl,yh,yn,b3,e2⟩ :=
    enlarge yH ((sup_comm X' P').trans (join_grows b.pq pl xl ph xh))
      (join_grows e.pr rl le_rfl rh zH) y hy
  obtain ⟨Z',zl,zh,zn,d3,e3⟩ :=
    enlarge zH ((sup_comm X' Q').trans (join_grows d.pq ql xl qh xh))
      ((sup_comm Y' R').trans (join_grows e.pq rl yl rh yh)) z hz
  exact ⟨P',Q',R',X',Y',Z',⟨pl,ph,pn⟩,⟨ql,qh,qn⟩,⟨rl,rh,rn⟩,
    ⟨xl,xh,xn⟩,⟨yl,yh,yn⟩,⟨zl,zh,zn⟩,
    gap_done u v w a1 a2 a3 ha,gap_done u x y b1 b2 b3 hb,
    gap_done v x z d1 d2 d3 hd,gap_done w y z e1 e2 e3 he⟩

end ExactStorage
end
