import Arithmetic.Bases.Triangles.RotaTriangleTradeSite

/-! # Each helper moves injectively along a line through a root -/
noncomputable section
namespace Rota.Triangle.Trade.Site
open Set
open scoped Classical

variable {G : Type*} [Group G] (w : Site G)

lemma fixed_root (l : Fin 6) :
    ∃ p ∈ w.root, ∀ q, w.helper q l (w.fixed l) = p (w.fixed l) := by
  fin_cases l
  · refine ⟨ref w.i w.r w.c,by simp [root,roots],?_⟩
    intro q
    exact (ref_snd w.i q w.c).trans (ref_snd _ _ _).symm
  · refine ⟨ref (w.i+1) w.b w.a,by simp [root,roots,b,a],?_⟩
    intro q
    exact (ref_snd w.i q w.b).trans (ref_fst _ _ _).symm
  · refine ⟨ref (w.i+2) w.s w.r,by simp [root,roots],?_⟩
    intro q
    exact (ref_fst (w.i+2) w.s q).trans (ref_fst _ _ _).symm
  · refine ⟨ref w.i w.r w.c,by simp [root,roots],?_⟩
    intro q
    exact (ref_fst (w.i+2) w.a q).trans (ref_third _ _ _).symm
  · refine ⟨ref (w.i+1) w.c w.s,by simp [root,roots],?_⟩
    intro q
    change ref w.i w.u (w.d q) w.i = ref (w.i+1) w.c w.s w.i
    rw [ref_fst,show ref (w.i+1) w.c w.s w.i = w.u by
      simpa only [inc_dec,u] using ref_third (w.i+1) w.c w.s]
  · refine ⟨ref (w.i+1) w.b w.a,by simp [root,roots,b,a],?_⟩
    intro q
    change ref w.i w.v (w.e q) w.i = ref (w.i+1) w.b w.a w.i
    rw [ref_fst,show ref (w.i+1) w.b w.a w.i = w.v by
      simpa only [inc_dec,v] using ref_third (w.i+1) w.b w.a]

lemma helper_inj (l : Fin 6) : Function.Injective (fun q => w.helper q l) := by
  intro q z e
  fin_cases l
  · change ref w.i q w.c = ref w.i z w.c at e
    simpa only [ref_fst] using congrFun e w.i
  · change ref w.i q w.b = ref w.i z w.b at e
    simpa only [ref_fst] using congrFun e w.i
  · change ref (w.i+2) w.s q = ref (w.i+2) w.s z at e
    have h := congrFun e (w.i+2+1)
    rw [ref_snd,ref_snd] at h
    exact h
  · change ref (w.i+2) w.a q = ref (w.i+2) w.a z at e
    have h := congrFun e (w.i+2+1)
    rw [ref_snd,ref_snd] at h
    exact h
  · change ref w.i w.u (w.d q) = ref w.i w.u (w.d z) at e
    apply third_inj_right w.s
    simpa only [ref_snd,d] using congrFun e (w.i+1)
  · change ref w.i w.v (w.e q) = ref w.i w.v (w.e z) at e
    apply third_inj_right w.a
    simpa only [ref_snd,e] using congrFun e (w.i+1)

lemma ref_det {p z : Tri G} (hp : p ∈ reference) (hz : z ∈ reference)
    (i j : Fin 3) (hij : i ≠ j) (hi : p i = z i) (hj : p j = z j) : p = z := by
  have aux (k : Fin 3) (h : p k = z k) (h' : p (k+1) = z (k+1)) : p = z := by
    calc
      p = ref k (p k) (p (k+1)) := (ref_eq p hp k).symm
      _ = ref k (z k) (z (k+1)) := by rw [h,h']
      _ = z := ref_eq z hz k
  rcases cases3 i j with h | rfl | rfl
  · exact (hij h.symm).elim
  · exact aux i hi hj
  exact aux (i+2) hj (by rw [dec_inc]; exact hi)

lemma moving_inj (l : Fin 6) (i : Fin 3) (hi : i ≠ w.fixed l) :
    Function.Injective (fun q => w.helper q l i) := by
  intro q z e
  obtain ⟨p,_,h⟩ := w.fixed_root l
  exact w.helper_inj l (ref_det (w.support_sub q (.inr ⟨l,rfl⟩))
    (w.support_sub z (.inr ⟨l,rfl⟩)) i _ hi e ((h q).trans (h z).symm))

end Rota.Triangle.Trade.Site
