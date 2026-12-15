import Arithmetic.Rank.Rational.KneserModel

/-! Completing each forbidden edge to a triple of orthogonal idempotents. -/
namespace RankGap.Kneser
open Module Transfer Graph922
noncomputable section
variable {K V W α : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {d : ℕ}

structure Block (K W : Type*) [Field K] [AddCommGroup W] [Module K W] (d : ℕ) where
  val : End K W
  id : val*val=val
  rank : rk val = d

namespace Block

def sep (P Q : Block K W d) : Prop := P.val*Q.val=0 ∧ Q.val*P.val=0

theorem sep.symm {P Q : Block K W d} (h : sep P Q) : sep Q P := ⟨h.2,h.1⟩

variable [FiniteDimensional K W]

theorem find (S : End K W) (hs : S*S=S) (h : rk S + d ≤ finrank K W) :
    ∃ Q : Block K W d, S*Q.val=0 ∧ Q.val*S=0 := by
  have hc := rk_complement hs
  have h' : (1-S)*(1-S) = 1-S := by rw [mul_sub,mul_one,sub_mul,one_mul,hs,sub_self,sub_zero]
  obtain ⟨R,hr,hd,h₁,h₂⟩ := subproj (1-S) h' (show d ≤ rk (1-S) by omega)
  rw [sub_mul,one_mul,sub_eq_self] at h₁
  rw [mul_sub,mul_one,sub_eq_self] at h₂
  exact ⟨⟨R,hr,hd⟩,h₁,h₂⟩

theorem one_more (P : Block K W d) (h : 3*d ≤ finrank K W) :
    ∃ Q : Block K W d, P.sep Q :=
  find _ P.id (by rw [P.rank]; omega)

theorem two_more (P Q : Block K W d) (hp : P.sep Q) (h : 3*d ≤ finrank K W) :
    ∃ R : Block K W d, P.sep R ∧ Q.sep R := by
  let S := P.val + Q.val
  have h₁ : P.val*S=P.val := by unfold S; rw [mul_add,P.id,hp.1,add_zero]
  have h₂ : Q.val*S=Q.val := by unfold S; rw [mul_add,Q.id,hp.2,zero_add]
  have h₃ : S*P.val=P.val := by unfold S; rw [add_mul,P.id,hp.2,add_zero]
  have h₄ : S*Q.val=Q.val := by unfold S; rw [add_mul,Q.id,hp.1,zero_add]
  have hs : S*S=S := by
    change (P.val+Q.val)*S = _
    rw [add_mul,h₁,h₂]
  have hd : rk S + d ≤ finrank K W := by
    unfold S
    rw [rk_orth_add P.id Q.id hp.1 hp.2,P.rank,Q.rank]
    omega
  obtain ⟨R,hr,hr'⟩ := find S hs hd
  exact ⟨R,⟨by rw [← h₁,mul_assoc,hr,mul_zero],by rw [← h₃,← mul_assoc,hr',zero_mul]⟩,
    ⟨by rw [← h₂,mul_assoc,hr,mul_zero],by rw [← h₄,← mul_assoc,hr',zero_mul]⟩⟩

def ofVertex (v : Vertex K (Fin d → K) W) : Block K W d :=
  ⟨v.P,v.P_id,by rw [rk_vertex,finrank_pi,Fintype.card_fin]⟩

variable (V) [FiniteDimensional K V]

def left (P : Block K W d) : Block K (W × V) d :=
  let v := (vertex_for P.id P.rank).choose
  ofVertex ⟨v.Q.prod 0,v.L ∘ₗ LinearMap.fst K W V,v.diag⟩

def right (P : Block K W d) : Block K (V × W) d :=
  let v := (vertex_for P.id P.rank).choose
  ofVertex ⟨(0 : (Fin d → K) →ₗ[K] V).prod v.Q,v.L ∘ₗ LinearMap.snd K V W,v.diag⟩

variable {V}

@[simp] theorem left_val (P : Block K W d) (x : W × V) :
    (P.left V).val x = (P.val x.1,0) := by
  change ((vertex_for P.id P.rank).choose.P x.1,0) = _
  rw [(vertex_for P.id P.rank).choose_spec]

@[simp] theorem right_val (P : Block K W d) (x : V × W) :
    (P.right V).val x = (0,P.val x.2) := by
  change (0,(vertex_for P.id P.rank).choose.P x.2) = _
  rw [(vertex_for P.id P.rank).choose_spec]

theorem sep.left (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {P Q : Block K W d} (h : sep P Q) : sep (P.left V) (Q.left V) := by
  constructor
  · apply LinearMap.ext; intro x
    rw [End.mul_apply,left_val,left_val,←End.mul_apply,h.1]; rfl
  · apply LinearMap.ext; intro x
    rw [End.mul_apply,left_val,left_val,←End.mul_apply,h.2]; rfl

theorem sep.right (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {P Q : Block K W d} (h : sep P Q) : sep (P.right V) (Q.right V) := by
  constructor
  · apply LinearMap.ext; intro x
    rw [End.mul_apply,right_val,right_val,←End.mul_apply,h.1]; rfl
  · apply LinearMap.ext; intro x
    rw [End.mul_apply,right_val,right_val,←End.mul_apply,h.2]; rfl

theorem apart (P : Block K W d) (Q : Block K V d) : sep (P.left V) (Q.right W) := by
  constructor
  · apply LinearMap.ext; intro x; simp only [End.mul_apply,right_val,left_val,map_zero]; rfl
  · apply LinearMap.ext; intro x; simp only [End.mul_apply,right_val,left_val,map_zero]; rfl

end Block
end
end RankGap.Kneser
