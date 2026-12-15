import Arithmetic.Arrangements.ExactSequences.VirtualDiagram

/-! Exact sequence certificates are exactly solutions of the printed equations. -/
noncomputable section
namespace Virtual.Syntax
open Term RankHom

variable (x : Input) {R : Type*} [Ring R]

def fill (A : Fin 3 → Matrix (w₂.ty x) (w₁.ty x) R)
    (B : Fin 3 → Matrix (z₂.ty x) (z₁.ty x) R)
    (S : Split (w₁.ty x) (m₁.ty x) (r₁.ty x) R)
    (T : Split (w₂.ty x) (m₂.ty x) (r₂.ty x) R) : ℕ → ℕ → ℕ → R
  | 0 => put m₁ w₁ x S.s
  | 1 => put w₁ m₁ x S.l
  | 2 => put r₁ m₁ x S.j
  | 3 => put m₁ r₁ x S.t
  | 4 => put m₂ w₂ x T.s
  | 5 => put w₂ m₂ x T.l
  | 6 => put r₂ m₂ x T.j
  | 7 => put m₂ r₂ x T.t
  | 8 => put w₂ w₁ x (A 0)
  | 9 => put w₂ w₁ x (A 1)
  | 10 => put w₂ w₁ x (A 2)
  | 11 => put z₂ z₁ x (B 0)
  | 12 => put z₂ z₁ x (B 1)
  | 13 => put z₂ z₁ x (B 2)
  | _ => 0

theorem compile : (∃ V : ℕ → R, request.holds x V) ↔
    HasAt R x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  constructor
  · rintro ⟨V,hV⟩
    obtain ⟨S,_⟩ := (request_iff x V).mp hV
    exact ⟨run D x V,run Z x V,⟨S⟩⟩
  · rintro ⟨A,B,⟨S⟩⟩
    let F := fill x A B S.src S.tgt
    have hd : run D x (bank F) = A := by
      funext i
      apply placed w₂ w₁ x F (8+i.val)
      fin_cases i <;> rfl
    have hz : run Z x (bank F) = B := by
      funext i
      apply placed z₂ z₁ x F (11+i.val)
      fin_cases i <;> rfl
    refine ⟨bank F,(request_iff x _).mpr ?_⟩
    rw [hd,hz]
    exact ⟨S, placed_frame w₁ m₁ x r₁ F 0 S.src rfl rfl rfl rfl,
      placed_frame w₂ m₂ x r₂ F 4 S.tgt rfl rfl rfl rfl⟩

theorem stable_iff (s : Code) :
    Stable R s ↔ ∃ t : Params, 0 < t.1 ∧ ∃ V : ℕ → R, request.holds (s,t) V := by
  constructor
  · rintro ⟨k,w,v,z,y,hk,h⟩
    exact ⟨(k,w,v,z,y),hk,(compile (s,k,w,v,z,y)).mpr h⟩
  · rintro ⟨⟨k,w,v,z,y⟩,hk,h⟩
    exact ⟨k,w,v,z,y,hk,(compile _).mp h⟩

end Virtual.Syntax
