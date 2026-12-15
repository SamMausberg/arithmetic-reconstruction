import Arithmetic.Arrangements.ExactSequences.VirtualFrame

/-! The arrow conditions, and the two given binary triples. -/
noncomputable section
namespace Virtual.Syntax
open Term Laws Primrec
variable {I J L U P W : Shape} {R : Type*} [Ring R]

def run (A : Fin 3 → Term I J) (x : Input) (V : ℕ → R) :=
  fun i => (A i).read x V

def diagram (A : Fin 3 → Term U I) (B : Fin 3 → Term P J) (C : Fin 3 → Term W L)
    (F : Frame I J L) (G : Frame U P W) : Laws :=
  join F.tests <| join G.tests <| join
    (all fun i => eqn (G.s.mul (A i)) ((B i).mul F.s))
    (all fun i => eqn (G.j.mul (B i)) ((C i).mul F.j))

theorem diagram_iff (A : Fin 3 → Term U I) (B : Fin 3 → Term P J) (C : Fin 3 → Term W L)
    (F : Frame I J L) (G : Frame U P W) (x : Input) (V : ℕ → R) :
    (diagram A B C F G).holds x V ↔
    ∃ S : Sequence (run A x V) (run B x V) (run C x V),
      F.fits x V S.src ∧ G.fits x V S.tgt := by
  simp only [diagram, join_iff, Frame.works, all_iff, eqn_iff, read_mul]
  constructor
  · rintro ⟨⟨S,hS⟩, ⟨T,hT⟩,h,j⟩
    rw [hS.1,hT.1] at h
    rw [hS.2.2.1,hT.2.2.1] at j
    exact ⟨⟨S,T,h,j⟩, hS,hT⟩
  · rintro ⟨S,hS,hT⟩
    refine ⟨⟨S.src,hS⟩, ⟨S.tgt,hT⟩,?_,?_⟩
    · rw [hS.1,hT.1]
      exact S.inj
    · rw [hS.2.2.1,hT.2.2.1]
      exact S.proj

def mult := Shape.dim (fun x => x.2.1) (fst.comp snd)
def w₁ := Shape.dim (fun x => x.2.2.1) (fst.comp (snd.comp snd))
def w₂ := Shape.dim (fun x => x.2.2.2.1) (fst.comp (snd.comp (snd.comp snd)))
def z₁ := Shape.dim (fun x => x.2.2.2.2.1) (fst.comp (snd.comp (snd.comp (snd.comp snd))))
def z₂ := Shape.dim (fun x => x.2.2.2.2.2) (snd.comp (snd.comp (snd.comp (snd.comp snd))))
def powN := order.prod mult
def r₁ := powN.sum z₁
def r₂ := powN.sum z₂
def m₁ := w₁.sum r₁
def m₂ := w₂.sum r₂

def src := Frame.fresh w₁ m₁ r₁ 0
def tgt := Frame.fresh w₂ m₂ r₂ 4
def D (i : Fin 3) := var w₂ w₁ (8+i.val)
def Z (i : Fin 3) := var z₂ z₁ (11+i.val)

def left (i : Fin 3) := coefficient (fun x => x.1.2.1) (fst.comp (snd.comp fst)) i
def right (i : Fin 3) := coefficient (fun x => x.1.2.2) (snd.comp (snd.comp fst)) i
def middle (i : Fin 3) : Term m₂ m₁ := (D i).diag (((left i).many mult).diag (Z i))
def last (i : Fin 3) : Term r₂ r₁ := ((right i).many mult).diag (Z i)
def request := diagram D middle last src tgt

variable (x : Input) (V : ℕ → R)
theorem run_middle : run middle x V = plus (run D x V)
    (plus (copies (Fin x.2.1) (coeff R x.1.1 x.1.2.1)) (run Z x V)) := by
  funext i
  simp only [run,middle,left,read_diag,read_many,read_coefficient]
  rfl

theorem run_last : run last x V = plus
    (copies (Fin x.2.1) (coeff R x.1.1 x.1.2.2)) (run Z x V) := by
  funext i
  simp only [run,last,right,read_diag,read_many,read_coefficient]
  rfl

theorem request_iff : request.holds x V ↔
    ∃ S : Sequence (run D x V) (plus (run D x V)
        (plus (copies (Fin x.2.1) (coeff R x.1.1 x.1.2.1)) (run Z x V)))
        (plus (copies (Fin x.2.1) (coeff R x.1.1 x.1.2.2)) (run Z x V)),
      src.fits x V S.src ∧ tgt.fits x V S.tgt := by
  rw [request,diagram_iff,run_middle,run_last]

end Virtual.Syntax
