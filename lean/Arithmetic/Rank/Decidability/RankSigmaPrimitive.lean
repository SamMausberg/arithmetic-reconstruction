import Arithmetic.Rank.Decidability.RankSigmaIterate

/-!
Every primitive recursive function in mathlib's textbook n-ary
presentation can be evaluated by a finite register box.
-/
namespace RankUniversal.Box
open List.Vector
noncomputable section

variable {n : ℕ}

def ViaVector (f : List.Vector ℕ n → ℕ) := Realizes (fun x => f (ofFn x))

theorem ViaVector.apply {α : Type} {f : List.Vector ℕ n → ℕ} (hf : ViaVector f)
    (v : (α → ℕ) → List.Vector ℕ n) (hv : ∀ i, Realizes (fun x => (v x).get i)) :
    Realizes (fun x => f (v x)) := by
  have hc := Realizes.comp (f := fun x => f (ofFn x))
    (g := fun i x => (v x).get i) hf hv
  exact hc.of_eq (fun x => by simp)

def childArg (x : Args (Fin n) → ℕ) : List.Vector ℕ (n+2) :=
  x none ::ᵥ x (some none) ::ᵥ ofFn (params x)

theorem child_input (i : Fin (n+2)) :
    Realizes (fun x => (childArg x).get i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [childArg,get_cons_zero] using input (α := Args (Fin n)) none
  · refine Fin.cases ?_ (fun r => ?_) j
    · simpa only [childArg,get_cons_succ,get_cons_zero] using input (α := Args (Fin n)) (some none)
    · simpa only [childArg,get_cons_succ,get_ofFn,params] using input (α := Args (Fin n))
        (some (some r))

def loopArg (f : List.Vector ℕ n → ℕ) (x : Fin (n+1) → ℕ) : Args (Fin n) → ℕ :=
  args (x 0) (f ((ofFn x).tail)) (fun i => x i.succ)

theorem loop_input {f : List.Vector ℕ n → ℕ} (hf : ViaVector f) (a : Args (Fin n)) :
    Realizes (fun x => loopArg f x a) := by
  rcases a with (_|(_|i))
  · exact input 0
  · apply hf.apply (fun x : Fin (n+1) → ℕ => (ofFn x).tail)
    intro j
    simpa only [tail_ofFn,get_ofFn] using input (α := Fin (n+1)) j.succ
  · exact input i.succ

theorem ViaVector.prec {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n+2) → ℕ}
    (hf : ViaVector f) (hg : ViaVector g) :
    ViaVector (fun v : List.Vector ℕ (n+1) =>
      Nat.rec (f v.tail) (fun y a => g (y ::ᵥ a ::ᵥ v.tail)) v.head) := by
  have hc := (hg.apply childArg child_input).iterate
  have he := hc.comp (g := fun i x => loopArg f x i) (loop_input hf)
  apply he.of_eq
  intro x
  change recurse (fun u => g (childArg u)) (loopArg f x) (x 0) = _
  simp only [head_ofFn]
  generalize x 0 = m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [recurse_succ,ih]
    simp [childArg,args,loopArg,tail_ofFn]

theorem via_primrec' {f : List.Vector ℕ n → ℕ} (h : Nat.Primrec' f) : ViaVector f := by
  induction h with
  | zero => exact blank
  | succ =>
    unfold ViaVector
    simpa only [head_ofFn] using successor (α := Fin 1) 0
  | get i =>
    unfold ViaVector
    simpa only [get_ofFn] using input i
  | comp g _ _ hf hg =>
    exact Realizes.comp (g := fun i x => g i (ofFn x)) hf hg
  | prec _ _ hf hg => exact hf.prec hg

theorem via_primrec {f : List.Vector ℕ n → ℕ} (h : Primrec f) : ViaVector f :=
  via_primrec' (Nat.Primrec'.of_prim h)

theorem realizes_primrec {f : (Fin n → ℕ) → ℕ} (h : Primrec f) : Realizes f := by
  have hv : Primrec (fun v : List.Vector ℕ n => v.get) := by
    exact Primrec.fin_curry.mpr Primrec.vector_get
  have he := via_primrec (h.comp hv)
  exact Realizes.of_eq he (fun x => by exact congrArg f (funext fun i => get_ofFn x i))

end
end RankUniversal.Box
