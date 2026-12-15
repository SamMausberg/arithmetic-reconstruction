import Arithmetic.Rank.Profiles.RootBoard

/-! A finite layout for every list of signed products, with shared named inputs. -/
namespace RankGap.Decoder.Layout
open NCPoly Module Transfer
noncomputable section
open scoped Classical

variable {Γ E σ D : Type*}

/-- Each variable gets a reference vertex in each orientation. -/
abbrev Label (Γ E σ : Type*) := Γ ⊕ E ⊕ σ

def showAt (i : σ) : Label Γ E σ := .inr (.inr i)

def copy (g : Γ) : Equation Γ :=
  [⟨false,some g,none⟩,⟨true,none,some g⟩]

variable (P : Gates Γ E σ)

def sheet : Label Γ E σ → Label Γ E σ → Equation Γ
  | .inl g, _ => copy g
  | .inr _, .inl g => copy g
  | .inr (.inl a), .inr _ => P.equation a
  | .inr (.inr _), .inr _ => []

def tested (u v : Label Γ E σ) : Prop := ∀ i : σ, u = showAt i → v ≠ showAt i

abbrev Side (D Γ : Type*) := D ⊕ D × Bool × Option Γ

abbrev Entries := Σ u, Σ v, Fin (sheet P u v).length

abbrev Axis :=
  ((Side (Label Γ E σ) Γ ⊕ Side (Label Γ E σ) Γ) ⊕ (Entries P ⊕ σ)) ⊕ Bool

def side (d : D) : Side D Γ → Mark Γ
  | .inl u => if u = d then .base else .empty
  | .inr (u,b,z) => if u = d then .term b z else .empty

def obsTag (u : Label Γ E σ) (i : σ) : Mark Γ :=
  if u = showAt i then .term false (some (P.output i)) else .empty

def leftTag (u : Label Γ E σ) : Axis P → Mark Γ
  | .inl (.inl (.inl e)) => side u e
  | .inl (.inr (.inl ⟨a,b,j⟩)) =>
      if a = u then .term false ((sheet P a b).get j).left else .empty
  | .inl (.inr (.inr i)) => obsTag P u i
  | _ => .empty

def rightTag (v : Label Γ E σ) : Axis P → Mark Γ
  | .inl (.inl (.inr e)) => side v e
  | .inl (.inr (.inl ⟨a,b,j⟩)) =>
      let t := (sheet P a b).get j
      if b = v then .term t.negative t.right else .empty
  | .inl (.inr (.inr i)) => obsTag P v i
  | _ => .empty

theorem side_base (d : D) (i : Side D Γ) : side d i = .base ↔ i = .inl d := by
  rcases i with u|⟨u,b,z⟩ <;> simp [side]
  split <;> simp_all

theorem obs_ne (u : Label Γ E σ) (i : σ) : obsTag P u i ≠ .base := by
  unfold obsTag
  split <;> simp

def left (u : Label Γ E σ) : Scheme (Axis P) Γ where
  tag := leftTag P u
  hub := .inl (.inl (.inl (.inl u)))
  key b z := .inl (.inl (.inl (.inr (u,b,z))))
  base := by
    rintro (((a|a)|(⟨a,b,j⟩|i))|_)
    · simp [leftTag,side_base]
    · simp [leftTag]
    · simp [leftTag]; split <;> simp
    · simp [leftTag,obs_ne]
    · simp [leftTag]
  occur := by intro b z; simp [leftTag,side]

def right (v : Label Γ E σ) : Scheme (Axis P) Γ where
  tag := rightTag P v
  hub := .inl (.inl (.inr (.inl v)))
  key b z := .inl (.inl (.inr (.inr (v,b,z))))
  base := by
    rintro (((a|a)|(⟨a,b,j⟩|i))|_)
    · simp [rightTag]
    · simp [rightTag,side_base]
    · simp [rightTag]; split <;> simp
    · simp [rightTag,obs_ne]
    · simp [rightTag]
  occur := by intro b z; simp [rightTag,side]

def board : Board Γ (Axis P) (Label Γ E σ) (Label Γ E σ) σ where
  row := left P
  col := right P
  check := tested
  apartRow _ _ := rfl
  apartCol _ _ := rfl
  spot i := .inl (.inr (.inr i))
  spot_inj := by intro i j; simp
  reader := showAt
  writer := showAt
  output := P.output
  rowRead := by intro i; simp [left,leftTag,obsTag]
  colRead := by intro i; simp [right,rightTag,obsTag]
  rowOff := by intro i j hij; simp [left,leftTag,obsTag,showAt,hij]
  colOff := by intro i j hij; simp [right,rightTag,obsTag,showAt,hij]

end
end RankGap.Decoder.Layout
