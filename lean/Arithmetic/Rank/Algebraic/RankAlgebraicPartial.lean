import Arithmetic.Rank.Algebraic.RankAlgebraicRanks

/-!
Partial injections act by partial permutation matrices in any specified
basis. The inverse is extended by zero away from the image.
-/
namespace RankAlgebraic
open RankGap.Transfer Module LinearMap
noncomputable section
open scoped Classical

variable {α β K W : Type*} [Field K] [AddCommGroup W] [Module K W]

def Partial (p : α → Option α) :=
  ∀ {x y z}, p x = some z → p y = some z → x = y

def reverse (p : α → Option α) (z : α) :=
  if h : ∃ x, p x = some z then some h.choose else none

namespace Partial
variable {p q : α → Option α}

theorem back (h : Partial p) {x z : α} (hx : p x = some z) :
    reverse p z = some x := by
  have he : ∃ y, p y = some z := ⟨x,hx⟩
  rw [reverse,dif_pos he,h he.choose_spec hx]

theorem reverse_partial (p : α → Option α) : Partial (reverse p) := by
  have undo {x z : α} (h : reverse p z = some x) : p x = some z := by
    unfold reverse at h
    split at h
    next he => exact Option.some.inj h ▸ he.choose_spec
    next => contradiction
  intro x y z h₁ h₂
  exact Option.some.inj ((undo h₁).symm.trans (undo h₂))

theorem reverse_out {z x : α} (h : reverse p z = some x) : p x = some z := by
  unfold reverse at h
  split at h
  next he => exact Option.some.inj h ▸ he.choose_spec
  next => contradiction

theorem bind (hp : Partial p) (hq : Partial q) : Partial (fun x => (p x).bind q) := by
  intro x y z hx hy
  obtain ⟨i,hi,hix⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨j,hj,hjy⟩ := Option.bind_eq_some_iff.mp hy
  rw [hq hix hjy] at hi
  exact hp hi hj

end Partial

def vector (b : Basis α K W) : Option α → W
  | some x => b x
  | none => 0

def act (b : Basis α K W) (p : α → Option α) : End K W :=
  b.constr K (fun i => vector b (p i))

@[simp] theorem act_basis (b : Basis α K W) (p : α → Option α) (x : α) :
    act b p (b x) = vector b (p x) := b.constr_basis K _ _

theorem act_bind (b : Basis α K W) (p q : α → Option α) :
    act b q * act b p = act b (fun x => (p x).bind q) := by
  apply b.ext
  intro x
  simp only [End.mul_apply,act_basis]
  cases p x <;> simp [vector]

def Permutation (b : Basis α K W) (F : End K W) := ∃ p, Partial p ∧ F = act b p

namespace Permutation
variable {b : Basis α K W} {F G : End K W}

theorem mul (hf : Permutation b F) (hg : Permutation b G) : Permutation b (F*G) := by
  obtain ⟨p,hp,rfl⟩ := hf
  obtain ⟨q,hq,rfl⟩ := hg
  exact ⟨_,hq.bind hp,act_bind _ _ _⟩

theorem reindex (h : Permutation b F) (e : α ≃ β) : Permutation (b.reindex e) F := by
  obtain ⟨p,hp,rfl⟩ := h
  let q (x : β) := (p (e.symm x)).map e
  have hq : Partial q := by
    intro x y z hx hy
    obtain ⟨u,hu,huz⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨v,hv,hvz⟩ := Option.map_eq_some_iff.mp hy
    rw [e.injective (huz.trans hvz.symm)] at hu
    exact e.symm.injective (hp hu hv)
  refine ⟨q,hq,?_⟩
  apply (b.reindex e).ext
  intro i
  rw [act_basis,Basis.reindex_apply,act_basis]
  unfold q
  cases p (e.symm i) <;> simp [vector]

end Permutation

def point (b : Basis α K W) (x : α) : End K W :=
  ((LinearMap.id : K →ₗ[K] K).smulRight (b x)).comp (b.coord x)

theorem point_rank [FiniteDimensional K W] (b : Basis α K W) (x : α) :
    rk (point b x) ≤ 1 := by
  unfold point
  exact (rk_comp_left _ _).trans ((rk_domain _).trans_eq (finrank_self K))

@[simp] theorem point_basis (b : Basis α K W) (x y : α) :
    point b x (b y) = if y = x then b y else 0 := by
  by_cases he : y = x
  · subst y
    simp [point]
  · simp [point,Basis.coord_apply,Basis.repr_self,he]

end
end RankAlgebraic
