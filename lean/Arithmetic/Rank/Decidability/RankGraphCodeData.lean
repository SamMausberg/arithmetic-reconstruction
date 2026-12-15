import Arithmetic.Rank.Decidability.RankGraphLabels

/-!
Combine all variable and equation listings into the input of the
effective graph compiler. Lists may repeat names and equations.
-/
namespace RankUniversal.Graphs.Front
open Postfix NCPoly
noncomputable section

variable (s : Instance)

def symbols :=
  (List.range (s.1+1)).map input ++
  ((forest s).map Prod.fst ++
  ((pairs s.2.1 s.2.1).map (fun p => lhs p.1 p.2) ++
  ((coords s).map (fun p => rhs p.1 p.2) ++
  ((coords s).map (fun p => mid p.1 p.2) ++
  (List.range s.2.1).map out))))

def ports := (List.range s.2.1).map (fun i => (i,out i))

def constraints :=
  forest s ++ ((coords s).map (factorCode s) ++
    ((coords s).map middleCode ++ (List.range s.2.1).map idemCode))

def data : GateData := (symbols s,ports s,constraints s,bound s)

theorem symbols_iff (z : ℕ) : z ∈ symbols s ↔ ∃ g, variableName s g = z := by
  simp only [symbols,coords,List.mem_append,range_iff,pairs_map,forest_names]
  constructor
  · rintro (⟨i,h⟩ | ⟨p,hp,h⟩ | ⟨i,j,h⟩ | ⟨i,j,h⟩ | ⟨i,j,h⟩ | ⟨i,h⟩)
    · exact ⟨.input i,h⟩
    · exact ⟨.wire ⟨p,hp⟩,h⟩
    · exact ⟨.left i j,h⟩
    · exact ⟨.right i j,h⟩
    · exact ⟨.middle i j,h⟩
    · exact ⟨.out i,h⟩
  · rintro ⟨g,rfl⟩
    cases g with
    | input i => exact Or.inl ⟨i,rfl⟩
    | wire p => exact Or.inr (Or.inl ⟨p.val,p.property,rfl⟩)
    | left i j => exact Or.inr (Or.inr (Or.inl ⟨i,j,rfl⟩))
    | right i j => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i,j,rfl⟩)))
    | middle i j => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,j,rfl⟩))))
    | out i => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i,rfl⟩))))

theorem ports_iff (z : ℕ × ℕ) :
    z ∈ ports s ↔ ∃ i : Fin s.2.1, (i.val,variableName s ((gates s).output i)) = z :=
  range_iff

theorem constraints_iff (z : Named) : z ∈ constraints s ↔ ∃ a, named s a = z := by
  simp only [constraints,coords,List.mem_append,forest_iff,pairs_map,range_iff]
  constructor
  · rintro (⟨p,hp,h⟩ | ⟨i,j,h⟩ | ⟨i,j,h⟩ | ⟨i,h⟩)
    · exact ⟨.arithmetic ⟨p,hp⟩,(named_arithmetic _ _).trans h⟩
    · exact ⟨.factor i j,(named_factor _ _ _).trans h⟩
    · exact ⟨.middle i j,h⟩
    · exact ⟨.idempotent i,h⟩
  · rintro ⟨a,rfl⟩
    cases a with
    | arithmetic p => exact Or.inl ⟨p.val,p.property,(named_arithmetic _ _).symm⟩
    | factor i j => exact Or.inr (Or.inl ⟨i,j,(named_factor _ _ _).symm⟩)
    | middle i j => exact Or.inr (Or.inr (Or.inl ⟨i,j,rfl⟩))
    | idempotent i => exact Or.inr (Or.inr (Or.inr ⟨i,rfl⟩))

def encodes : Encodes (data s) (gates s) where
  varName := variableName s
  eqName := equationName s
  outName := Fin.val
  var_inj := variable_injective s
  eq_inj := equation_injective s
  out_inj := Fin.val_injective
  inputs := symbols_iff s
  outputs := ports_iff s
  equations := constraints_iff s

end
end RankUniversal.Graphs.Front
