import Arithmetic.Rank.Decidability.RankSigmaNames

/-!
Primitive-recursive rendering of variable-length register programs.
The internal register type varies with the input, so only its
printed labels and instruction words have to be primitive recursive.
-/
namespace RankUniversal.Postfix
open NCPoly Polynomial Machine Primrec
noncomputable section

variable {α : Type*} [Primcodable α] {b : Box Unit} {n : α → ℕ}

def Labelled (b : Box Unit) (n : α → ℕ) (i : ∀ z, Source b (n z)) : Prop :=
  Primrec (fun z => label b (n z) (i z))

def Written (b : Box Unit) (n : α → ℕ) (x : ∀ z, Expr (Letter (Source b (n z)))) : Prop :=
  Primrec (fun z => serialize (name b (n z)) (x z))

def Render (b : Box Unit) (n : α → ℕ) (r : ∀ z, Rule (Source b (n z))) : Prop :=
  Written b n (fun z => Rule.op (e .Z) (e .Z') (e .H) (fun j => e (.X j))
    (fun j => e (.B j)) (r z))

theorem fixed_label (b : Box Unit) (n : α → ℕ) (v : Fixed b) :
    Labelled b n (fun z => fixed b (n z) v) :=
  (Primrec.const (ordinal b v)).of_eq (fun _ => (label_fixed _ _ _).symm)

theorem dynamic_label (b : Box Unit) {i : α → ℕ} (hn : Primrec n) (hi : Primrec i) :
    Labelled b n (fun z => dynamic b (n z) (i z)) :=
  nat_add.comp (const (base b)) (nat_min.comp hi hn)

namespace Written

variable {x y : ∀ z, Expr (Letter (Source b (n z)))}

theorem add (hx : Written b n x) (hy : Written b n y) :
    Written b n (fun z => x z + y z) :=
  list_append.comp (list_append.comp hx hy) (const [(3,0)])

theorem neg (hx : Written b n x) : Written b n (fun z => - x z) :=
  list_append.comp hx (const [(2,0)])

theorem sub (hx : Written b n x) (hy : Written b n y) :
    Written b n (fun z => x z - y z) := hx.add hy.neg

theorem mul (hx : Written b n x) (hy : Written b n y) :
    Written b n (fun z => x z * y z) :=
  list_append.comp (list_append.comp hx hy) (const [(4,0)])

theorem one (b : Box Unit) (n : α → ℕ) : Written b n (fun _ => 1) :=
  const [(1,1)]

theorem P (b : Box Unit) (n : α → ℕ) : Written b n (fun _ => e .P) :=
  const [(0,1)]

theorem Z (b : Box Unit) (n : α → ℕ) : Written b n (fun _ => e .Z) :=
  const [(0,4)]

theorem Z' (b : Box Unit) (n : α → ℕ) : Written b n (fun _ => e .Z') :=
  const [(0,5)]

theorem H (b : Box Unit) (n : α → ℕ) : Written b n (fun _ => e .H) :=
  const [(0,2)]

theorem V (b : Box Unit) (n : α → ℕ) : Written b n (fun _ => e .V) :=
  const [(0,7)]

theorem J₀ (b : Box Unit) (n : α → ℕ) : Written b n (fun _ => e .J₀) :=
  const [(0,17)]

theorem J₁ (b : Box Unit) (n : α → ℕ) : Written b n (fun _ => e .J₁) :=
  const [(0,18)]

end Written

namespace Labelled
variable {i : ∀ z, Source b (n z)}

theorem X (h : Labelled b n i) : Written b n (fun z => e (.X (i z))) :=
  list_cons.comp ((const 0).pair (nat_add.comp (nat_mul.comp (const 3) h) (const 27))) (const [])

theorem B (h : Labelled b n i) : Written b n (fun z => e (.B (i z))) :=
  list_cons.comp ((const 0).pair (nat_add.comp
    (nat_add.comp (nat_mul.comp (const 3) h) (const 1)) (const 27))) (const [])

theorem C (h : Labelled b n i) : Written b n (fun z => e (.C (i z))) :=
  list_cons.comp ((const 0).pair (nat_add.comp
    (nat_add.comp (nat_mul.comp (const 3) h) (const 2)) (const 27))) (const [])

end Labelled

namespace Render

variable {i : ∀ z, Source b (n z)} {y v : ∀ z, Rule (Source b (n z))}

theorem zero (b : Box Unit) (n : α → ℕ) : Render b n (fun _ => .zero) := Written.one b n

theorem one (b : Box Unit) (n : α → ℕ) : Render b n (fun _ => .one) := Written.Z b n

theorem time (b : Box Unit) (n : α → ℕ) : Render b n (fun _ => .time) := Written.H b n

theorem copy (h : Labelled b n i) : Render b n (fun z => .copy (i z)) := h.X

theorem inc (h : Labelled b n i) : Render b n (fun z => .inc (i z)) := (Written.Z b n).mul h.X

theorem dec (h : Labelled b n i) : Render b n (fun z => .dec (i z)) :=
  h.B.add (((Written.Z' b n).mul h.X).mul ((Written.one b n).sub h.B))

theorem branch (h : Labelled b n i) (hy : Render b n y) (hv : Render b n v) :
    Render b n (fun z => .branch (i z) (y z) (v z)) := by
  unfold Render at hy hv
  exact (hy.mul h.B).add (hv.mul ((Written.one b n).sub h.B))

theorem gate (hy : Render b n y) (hv : Render b n v) :
    Render b n (fun z => Machine.gate (y z) (v z)) :=
  branch (fixed_label b n (.inl .phase)) (branch (fixed_label b n (.inl .batch)) hy hv) hv

theorem choose {p : α → Prop} [DecidablePred p] (h : PrimrecPred p)
    (hy : Render b n y) (hv : Render b n v) :
    Render b n (fun z => if p z then y z else v z) := by
  unfold Render Written at *
  exact (Primrec.ite h hy hv).of_eq (fun z => by by_cases hp : p z <;> simp [hp])

theorem rename {τ : Type*} (f : ∀ z, τ → Source b (n z))
    (hf : ∀ r, Labelled b n (fun z => f z r)) (hv : Render b n v) (r : Rule τ) :
    Render b n (fun z => Rule.rename (f z) (v z) r) := by
  induction r with
  | zero => exact zero b n
  | one => exact one b n
  | time => exact hv
  | copy i => exact copy (hf i)
  | inc i => exact inc (hf i)
  | dec i => exact dec (hf i)
  | branch i y v hy hv => exact branch (hf i) hy hv

end Render

theorem rename_rename {ι κ τ : Type*} (f : κ → τ) (t : Rule τ) (g : ι → κ) (u : Rule κ)
    (r : Rule ι) : Rule.rename f t (Rule.rename g u r) =
      Rule.rename (f ∘ g) (Rule.rename f t u) r := by
  induction r <;> simp [Rule.rename, *]
end
end RankUniversal.Postfix
