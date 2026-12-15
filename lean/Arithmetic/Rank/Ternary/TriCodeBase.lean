import Arithmetic.Rank.Circuits.GateRender

/-!
# Finite named circuits for the three-axis construction

A line carries an equation identifier, an operation bit, and three atom
identifiers. Atom numbers zero and one are reserved. The name of an
ordinary variable is offset by two. The source alphabet need not be
finite, since only the support of the listed circuit is retained.
-/
namespace RankUniversal.Graphs.Three
open RankGap.Ternary

abbrev Code := Bool × ℕ × ℕ × ℕ
abbrev Line := ℕ × Code
abbrev Program := List Line

def variableId (n : ℕ) := n + 2

variable {Γ E : Type*}

def atom (f : Γ → ℕ) : Atom Γ → ℕ
  | .zero => 0
  | .one => 1
  | .var a => variableId (f a)

def code (f : Γ → ℕ) (g : Gate Γ) : Code :=
  (decide (g.op = .mul),atom f g.x,atom f g.y,atom f g.z)

def args (p : Line) : List ℕ := [p.2.2.1,p.2.2.2.1,p.2.2.2.2]

def atoms (L : Program) : List ℕ := 0 :: 1 :: L.flatMap args

theorem atom_inj {f : Γ → ℕ} (inj : Function.Injective f) :
    Function.Injective (atom f) := by
  intro x y
  cases x <;> cases y <;> simp [atom,variableId,inj.eq_iff]

theorem flat_iff {α β δ : Type*} {l : List α} {f : β → α} (h : Lists l f)
    (r : α → List δ) (x : δ) : x ∈ l.flatMap r ↔ ∃ i, x ∈ r (f i) := by
  simp only [List.mem_flatMap,h _]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,hx⟩
    exact ⟨i,hx⟩
  · rintro ⟨i,hx⟩
    exact ⟨_,⟨i,rfl⟩,hx⟩

structure Represents (L : Program) (D : Circuit Γ E) where
  varId : Γ → ℕ
  eqId : E → ℕ
  vars_inj : Function.Injective varId
  eqs_inj : Function.Injective eqId
  lines : Lists L (fun i => (eqId i, code varId (D i)))

namespace Represents
open Support
open scoped Classical
variable [Fintype E] {L : Program} {D : Circuit Γ E} (h : Represents L D)

def v (x : Wire D) := h.varId x.val

theorem v_inj : Function.Injective h.v :=
  h.vars_inj.comp Subtype.val_injective

theorem shrink_eq (a : Atom Γ) (ha : vars a ⊆ used D) :
    atom h.v (shrink D a) = atom h.varId a := by
  cases a with
  | zero | one => rfl
  | var x =>
    have hx : x ∈ used D := ha (by simp [vars])
    simp [shrink,hx,atom,v]

theorem code_eq (i : E) :
    code h.v (small D i) = code h.varId (D i) := by
  have sub : symbols (D i) ⊆ used D := by
    exact fun _ ha => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,ha⟩
  rw [code,code,small]
  simp only [h.shrink_eq (D i).x ((Finset.subset_union_left.trans
    Finset.subset_union_left).trans sub),h.shrink_eq (D i).y
    ((Finset.subset_union_right.trans Finset.subset_union_left).trans sub),
    h.shrink_eq (D i).z (Finset.subset_union_right.trans sub)]

theorem small_lines : Lists L (fun i => (h.eqId i,code h.v (small D i))) := by
  simp only [h.code_eq]
  exact h.lines

omit [Fintype E] in
theorem var_mem (x : Γ) (a : Atom Γ) (ha : x ∈ vars a) :
    atom h.varId a = variableId (h.varId x) := by
  cases a <;> simp [vars] at ha
  subst x
  rfl

theorem support_atoms : Lists (atoms L) (atom h.v) := by
  intro n
  rw [atoms,List.mem_cons,List.mem_cons,flat_iff h.small_lines]
  constructor
  · rintro (rfl|rfl|⟨i,hi⟩)
    · exact ⟨.zero,rfl⟩
    · exact ⟨.one,rfl⟩
    · simp only [args,code,List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl <;> exact ⟨_,rfl⟩
  · rintro ⟨a,rfl⟩
    cases a with
    | zero => exact .inl rfl
    | one => exact .inr (.inl rfl)
    | var x =>
      obtain ⟨i,_,ha⟩ := Finset.mem_biUnion.mp x.property
      refine .inr (.inr ⟨i,?_⟩)
      rw [h.code_eq]
      simp only [args,code,List.mem_cons,atom,v,List.not_mem_nil,or_false]
      simp only [symbols,Finset.mem_union] at ha
      rcases ha with (ha|ha)|ha
      · exact .inl (h.var_mem _ _ ha).symm
      · exact .inr (.inl (h.var_mem _ _ ha).symm)
      · exact .inr (.inr (h.var_mem _ _ ha).symm)

end Represents
end RankUniversal.Graphs.Three
