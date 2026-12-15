import Arithmetic.Bases.Exceptional.RotaBlockShape

/-! Invariance of a mask and its spanning test under reindexing. -/
noncomputable section
namespace Rota.Block
open Matrix
open scoped Classical
variable {I J H K : Type*} [Field K]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]

open Set
variable {P : Type*} [Fintype P] {known : P → Prop} {k : ℕ}

def transport (e : I ≃ J) (p : Equiv.Perm I) : Equiv.Perm J := (e.symm.trans p).trans e
def moved (e : I ≃ J) (D : I → Set I) (j : J) : Set J := e '' D (e.symm j)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma Mask.moved {D : I → Set I} (h : Mask D k) (e : I ≃ J) : Mask (Block.moved e D) k := by
  refine ⟨fun _ => (ncard_image_of_injective _ e.injective).trans (h.size _),?_⟩
  intro j
  have he : {i | j ∈ Block.moved e D i} = e '' {i | e.symm j ∈ D i} := by
    ext i
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    simp [Block.moved]
  rw [he,ncard_image_of_injective _ e.injective,h.degree]

omit [DecidableEq I] [DecidableEq J] [Fintype P] in
lemma Test.moved {D : I → Set I} {p : P → Equiv.Perm I} {X : P → Sq J K} (e : I ≃ J)
    (h : Test D p (fun a => (X a).submatrix e e)) :
    Test (Block.moved e D) (fun a => transport e (p a)) X := by
  intro j v hv hz
  obtain ⟨i,rfl⟩ := e.surjective j
  have he : v ∘ e = 0 := by
    apply h i
    · intro l hl
      exact hv _ (by simpa [Block.moved])
    intro a
    have hs := hz a
    unfold evalCol at hs
    rw [← e.sum_comp] at hs
    simpa only [evalCol,submatrix_apply,Function.comp_apply,transport,Equiv.trans_apply,
      Equiv.symm_apply_apply] using hs
  funext l
  obtain ⟨j,rfl⟩ := e.surjective l
  exact congrFun he j

lemma Case.reindex (h : Case I K known) (e : I ≃ J) : Case J K known := by
  intro X hx
  obtain ⟨D,p,hd,hp⟩ := h (fun a => (X a).submatrix e e)
    (fun a => by simpa only [det_submatrix_equiv_self] using hx a)
  refine ⟨_,fun a => transport e (p a),hd.moved e,?_⟩
  intro Y hy hy'
  obtain ⟨q,hq,ht⟩ := hp (fun a => (Y a).submatrix e e)
    (fun a => by simpa only [det_submatrix_equiv_self] using hy a)
    (fun a ha => by simp only [hy' a ha])
  exact ⟨fun a => transport e (q a),fun a ha => congrArg _ (hq a ha),ht.moved e⟩

theorem Case.given (h : Case I K known) : Case I K (fun _ : P => True) := by
  intro X hx
  obtain ⟨D,p,hd,hp⟩ := h X hx
  obtain ⟨q,_,hq⟩ := hp X hx (fun _ _ => rfl)
  refine ⟨D,q,hd,?_⟩
  intro Y _ he
  have hy : Y = X := funext (fun a => he a trivial)
  exact ⟨q,fun _ _ => rfl,by rwa [hy]⟩

theorem Case.add {m n : ℕ} (h : Case (Fin m) K known) (h' : Case (Fin n) K known) :
    Case (Fin (m+n)) K known :=
  (h.joined h').reindex finSumFinEquiv

end Rota.Block
