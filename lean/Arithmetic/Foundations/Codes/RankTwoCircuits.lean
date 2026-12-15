import Arithmetic.Foundations.Codes.RankTwoCompletion

/-!
# Arithmetic circuits as partial matrices

A wire carries one scalar, stored in a column (x, 1). Each row of a
local construction uses at most one wire column. Thus even when two
wires coincide, no two prescribed products compete for the same entry.
Conjunction takes disjoint unions of the local rows and columns.
Quantifying a wire turns its column into a local one.
-/

namespace RankTwoCircuits

open RankTwoCompletion RankTwoGates

variable {K A R C : Type} [Field K]

def link (v : A → K) (u : Vec K) : Option (A × K) → Prop
  | none => True
  | some (a, t) => dot u (v a, 1) = t

def localTests (U : R → Vec (Option K)) (V : C → Vec (Option K))
    (T : R → C → Option K) (W : R → Option (A × K)) (v : A → K) : Prop :=
  ∃ (u : R → Vec K) (w : C → Vec K),
    (∀ i, agrees (U i) (u i) ∧ link v (u i) (W i)) ∧
    (∀ j, agrees (V j) (w j)) ∧ ∀ i j, fits (T i j) (dot (u i) (w j))

/-- One finite pattern, consisting solely of blanks, zeros and ones,
tests the relation at every assignment of the wires. The cost counts
local rows and columns. -/
def Expressible (cost : ℕ) (P : (A → K) → Prop) : Prop :=
  ∃ (R C : Type) (_ : Fintype R) (_ : Fintype C)
    (U : R → Vec (Option K)) (V : C → Vec (Option K))
    (T : R → C → Option K) (W : R → Option (A × K)),
    Fintype.card R + Fintype.card C ≤ cost ∧
    (∀ i, binaryPair (U i)) ∧ (∀ j, binaryPair (V j)) ∧ (∀ i j, binary (T i j)) ∧
    (∀ i, binary ((W i).map Prod.snd)) ∧ ∀ v, P v ↔ localTests U V T W v

namespace Expressible

theorem weaken {m n : ℕ} {P : (A → K) → Prop} (h : Expressible m P) (hle : m ≤ n) :
    Expressible n P := by
  obtain ⟨R,C,r,c,U,V,T,W,hc,rest⟩ := h
  exact ⟨R,C,r,c,U,V,T,W,hc.trans hle,rest⟩

theorem trivial : Expressible 0 (fun _ : A → K => True) := by
  refine ⟨Empty, Empty, inferInstance, inferInstance, Empty.elim, Empty.elim,
    Empty.elim, Empty.elim, by simp, fun i => i.elim, fun i => i.elim,
    fun i => i.elim, fun i => i.elim, ?_⟩
  exact fun _ => ⟨fun _ => ⟨Empty.elim, Empty.elim, fun i => i.elim,
    fun i => i.elim, fun i => i.elim⟩,
    fun _ => True.intro⟩

theorem const (a : A) (k : K) (hk : binary (some k)) :
    Expressible 1 (fun v : A → K => v a = k) := by
  refine ⟨Unit, Empty, inferInstance, inferInstance, fun _ => (some 1, some 0),
    Empty.elim, fun _ => Empty.elim, fun _ => some (a,k), by simp,
    fun _ => ⟨one_bit, zero_bit⟩, fun i => i.elim, fun _ i => i.elim, fun _ => hk, ?_⟩
  intro v
  constructor
  · intro h
    exact ⟨fun _ => (1,0), Empty.elim, fun _ => by simp [agrees, link, dot, h],
      fun i => i.elim, fun _ i => i.elim⟩
  · rintro ⟨u, _, hu, _, _⟩
    have h := hu ()
    simp [agrees, link, dot] at h
    simpa [h.1.1, h.1.2] using h.2

theorem and {m n : ℕ} {P Q : (A → K) → Prop}
    (hp : Expressible m P) (hq : Expressible n Q) :
    Expressible (m + n) (fun v => P v ∧ Q v) := by
  obtain ⟨R, C, r, c, U, V, T, W, hm, hu, hv, ht, hw, hp⟩ := hp
  obtain ⟨S, D, s, d, X, Y, F, G, hn, hx, hy, hf, hg, hq⟩ := hq
  let H : R ⊕ S → C ⊕ D → Option K :=
    Sum.elim (fun i => Sum.elim (T i) (fun _ => none))
      (fun i => Sum.elim (fun _ => none) (F i))
  refine ⟨R ⊕ S, C ⊕ D, inferInstance, inferInstance, Sum.elim U X, Sum.elim V Y,
    H, Sum.elim W G, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_sum]
    omega
  · rintro (i | i)
    · exact hu i
    · exact hx i
  · rintro (j | j)
    · exact hv j
    · exact hy j
  · rintro (i | i) (j | j)
    · exact ht i j
    · exact blank
    · exact blank
    · exact hf i j
  · rintro (i | i)
    · exact hw i
    · exact hg i
  · intro v
    simp only [hp, hq]
    constructor
    · rintro ⟨⟨u, w, h₁, h₂, h₃⟩, ⟨x, y, h₄, h₅, h₆⟩⟩
      refine ⟨Sum.elim u x, Sum.elim w y, ?_, ?_, ?_⟩
      · rintro (i | i)
        · exact h₁ i
        · exact h₄ i
      · rintro (j | j)
        · exact h₂ j
        · exact h₅ j
      · rintro (i | i) (j | j)
        · exact h₃ i j
        · exact fits_none _
        · exact fits_none _
        · exact h₆ i j
    · rintro ⟨u, w, h₁, h₂, h₃⟩
      exact ⟨⟨u ∘ Sum.inl, w ∘ Sum.inl, fun i => h₁ (.inl i), fun j => h₂ (.inl j),
        fun i j => h₃ (.inl i) (.inl j)⟩,
        ⟨u ∘ Sum.inr, w ∘ Sum.inr, fun i => h₁ (.inr i), fun j => h₂ (.inr j),
        fun i j => h₃ (.inr i) (.inr j)⟩⟩

private def keepWire : Option (Option A × K) → Option (A × K)
  | some (some i, t) => some (i, t)
  | _ => none

private def closeWire : Option (Option A × K) → Option K
  | some (none, t) => some t
  | _ => none

private theorem close_iff (v : A → K) (x : K) (u : Vec K)
    (l : Option (Option A × K)) :
    link (fun i => i.elim x v) u l ↔
      link v u (keepWire l) ∧ fits (closeWire l) (dot u (x,1)) := by
  rcases l with _ | ⟨_ | i, t⟩ <;> simp [keepWire, closeWire, link]

/-- Turn one wire into a fresh local column. -/
theorem bind {m : ℕ} {P : K → (A → K) → Prop}
    (h : Expressible m (fun v : Option A → K => P (v none) (fun i => v (some i)))) :
    Expressible (m + 1) (fun v => ∃ x, P x v) := by
  obtain ⟨R, C, r, c, U, V, T, W, hm, hu, hv, ht, hw, hp⟩ := h
  let V' (j : Option C) := j.elim (none, some 1) V
  let T' (i : R) (j : Option C) := j.elim (closeWire (W i)) (T i)
  refine ⟨R, Option C, r, inferInstance, U, V', T', keepWire ∘ W, ?_, hu, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_option]
    omega
  · rintro (_ | j)
    · exact ⟨blank, one_bit⟩
    · exact hv j
  · rintro i (_ | j)
    · change binary (closeWire (W i))
      have hi := hw i
      generalize W i = l at hi ⊢
      rcases l with _ | ⟨_ | k,t⟩
      · exact blank
      · exact hi
      · exact blank
    · exact ht i j
  · intro i
    have hi := hw i
    change binary ((keepWire (W i)).map Prod.snd)
    cases he : W i with
    | none => exact blank
    | some p =>
      rw [he] at hi
      rcases p with ⟨_ | k,t⟩
      · exact blank
      · exact hi
  · intro v
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨u, w, h₁, h₂, h₃⟩ := (hp (fun i => i.elim x v)).mp hx
      refine ⟨u, fun j => j.elim (x,1) w, fun i =>
        ⟨(h₁ i).1, ((close_iff v x _ _).mp (h₁ i).2).1⟩, ?_, ?_⟩
      · rintro (_ | j)
        · exact ⟨fits_none _, (fits_some _ _).mpr rfl⟩
        · exact h₂ j
      · rintro i (_ | j)
        · exact ((close_iff v x _ _).mp (h₁ i).2).2
        · exact h₃ i j
    · rintro ⟨u, w, h₁, h₂, h₃⟩
      have he : w none = ((w none).1,1) :=
        Prod.ext rfl ((fits_some _ _).mp (h₂ none).2)
      refine ⟨(w none).1, (hp (fun i => i.elim (w none).1 v)).mpr ?_⟩
      refine ⟨u, fun j => w (some j), fun i => ⟨(h₁ i).1, (close_iff _ _ _ _).mpr
        ⟨(h₁ i).2, ?_⟩⟩, fun j => h₂ (some j), fun i j => h₃ i (some j)⟩
      rw [← he]
      exact h₃ i none

end Expressible

section Matrices

open scoped Classical

private noncomputable def wireEntry (p : Option (A × K)) (a : A) : Option K :=
  match p with
  | none => none
  | some (i, t) => if i = a then some t else none

private theorem wire_iff (v : A → K) (u : Vec K) (l : Option (A × K)) :
    link v u l ↔ ∀ a, fits (wireEntry l a) (dot u (v a, 1)) := by
  rcases l with _ | ⟨i,t⟩
  · exact ⟨fun _ _ => fits_none _, fun _ => True.intro⟩
  constructor
  · intro h a
    by_cases e : i = a
    · subst a
      simpa [wireEntry] using (show dot u (v i, 1) = t from h)
    · simp [wireEntry, e]
  · intro h
    simpa [wireEntry, link] using h i

/-- Pin the exposed scalar columns and use an identity pivot of order two. -/
def instanceMatrix (U : R → Vec (Option K)) (V : C → Vec (Option K))
    (T : R → A ⊕ C → Option K) (p : A → Option K) :=
  partialMatrix U (Sum.elim (fun i => (p i, some 1)) V) T

/-- The same partial matrix works for all choices of the scalar pins.
Only the first entries of the exposed columns depend on these choices. -/
def Represented [Fintype A] (cost : ℕ) (P : (A → K) → Prop) : Prop :=
  ∃ (R C : Type) (_ : Fintype R) (_ : Fintype C)
    (U : R → Vec (Option K)) (V : C → Vec (Option K)) (T : R → A ⊕ C → Option K),
    Fintype.card R + Fintype.card C ≤ cost ∧
    (∀ p : A → Option K, (∀ a, binary (p a)) → ∀ i j, binary (instanceMatrix U V T p i j)) ∧
    ∀ p : A → Option K, Completable (instanceMatrix U V T p) ↔
      ∃ v : A → K, (∀ a, fits (p a) (v a)) ∧ P v

theorem Expressible.matrix [Fintype A] {m : ℕ} {P : (A → K) → Prop} (h : Expressible m P) :
    Represented m P := by
  obtain ⟨R, C, r, c, U, V, T, W, hm, hu, hv, ht, hw, hp⟩ := h
  let B : R → A ⊕ C → Option K := fun i => Sum.elim (wireEntry (W i)) (T i)
  refine ⟨R, C, r, c, U, V, B, hm, ?_, ?_⟩
  · intro p hb
    refine binary_entries _ _ _ hu ?_ ?_
    · rintro (a | j)
      · exact ⟨hb a, one_bit⟩
      · exact hv j
    · rintro i (a | j)
      · change binary (wireEntry (W i) a)
        have hi := hw i
        generalize W i = l at hi ⊢
        rcases l with _ | ⟨j,t⟩
        · exact blank
        · simp only [wireEntry]
          split
          · exact hi
          · exact blank
      · exact ht i j
  · intro p
    rw [instanceMatrix, dot_tests_iff]
    constructor
    · rintro ⟨u, w, h₁, h₂, h₃⟩
      let v := fun a => (w (.inl a)).1
      have he (a : A) : w (.inl a) = (v a, 1) :=
        Prod.ext rfl ((fits_some _ _).mp (h₂ (.inl a)).2)
      refine ⟨v, fun a => (h₂ (.inl a)).1, (hp v).mpr
        ⟨u, w ∘ Sum.inr, fun i => ⟨h₁ i, (wire_iff v _ _).mpr ?_⟩,
          fun j => h₂ (.inr j), fun i j => h₃ i (.inr j)⟩⟩
      intro a
      rw [← he]
      exact h₃ i (.inl a)
    · rintro ⟨v, hpin, h'⟩
      obtain ⟨u, w, h₁, h₂, h₃⟩ := (hp v).mp h'
      refine ⟨u, Sum.elim (fun a => (v a,1)) w, fun i => (h₁ i).1, ?_, ?_⟩
      · rintro (a | j)
        · exact ⟨hpin a, (fits_some _ _).mpr rfl⟩
        · exact h₂ j
      · rintro i (a | j)
        · exact (wire_iff v _ _).mp (h₁ i).2 a
        · exact h₃ i j

end Matrices

namespace Primitive

/-- The fourth row copies the last wire in a subtraction and implements
the last step of a negative quotient in a division. -/
def rows : Fin 4 → Vec (Option K) :=
  ![(some 1, none), (none, some 1), (none, none), (some 1, none)]

def cols (d : Bool) : Fin 3 → Vec (Option K) :=
  ![(some 1, none), (none, some 0), if d then (some 0, none) else (none, some 1)]

def table (d : Bool) : Fin 4 → Fin 3 → Option K :=
  ![![some 0, none, none], ![some 0, some 1, none],
    ![none, some 1, some 1], ![none, none, if d then some 1 else some 0]]

def wires (a b z : A) : Fin 4 → Option (A × K) :=
  ![some (a, 0), none, some (b, 0), some (z, 0)]

def rowValues (l q u v t : K) : Fin 4 → Vec K :=
  ![(1,l), (q,1), (u,v), (1,t)]

def colValues (d : Bool) (p w c : K) : Fin 3 → Vec K :=
  ![(1,p), (w,0), if d then (0,c) else (c,1)]

lemma choose_rows (U : Fin 4 → Vec K) (h : ∀ i, agrees (rows i) (U i)) :
    ∃ l q u v t, U = rowValues l q u v t := by
  refine ⟨(U 0).2, (U 1).1, (U 2).1, (U 2).2, (U 3).2, ?_⟩
  have h0 : (U 0).1 = 1 := (fits_some _ _).mp (h 0).1
  have h1 : (U 1).2 = 1 := (fits_some _ _).mp (h 1).2
  have h3 : (U 3).1 = 1 := (fits_some _ _).mp (h 3).1
  funext i
  fin_cases i
  · exact Prod.ext h0 rfl
  · exact Prod.ext rfl h1
  · exact Prod.ext rfl rfl
  · exact Prod.ext h3 rfl

lemma choose_cols (d : Bool) (V : Fin 3 → Vec K) (h : ∀ i, agrees (cols d i) (V i)) :
    ∃ p w c, V = colValues d p w c := by
  have h0 : (V 0).1 = 1 := (fits_some _ _).mp (h 0).1
  have h1 : (V 1).2 = 0 := (fits_some _ _).mp (h 1).2
  cases d
  · refine ⟨(V 0).2, (V 1).1, (V 2).1, ?_⟩
    have h2 : (V 2).2 = 1 := (fits_some _ _).mp (h 2).2
    funext i
    fin_cases i
    · exact Prod.ext h0 rfl
    · exact Prod.ext rfl h1
    · exact Prod.ext rfl h2
  · refine ⟨(V 0).2, (V 1).1, (V 2).2, ?_⟩
    have h2 : (V 2).1 = 0 := (fits_some _ _).mp (h 2).1
    funext i
    fin_cases i
    · exact Prod.ext h0 rfl
    · exact Prod.ext rfl h1
    · exact Prod.ext h2 rfl

lemma check_table (d : Bool) (a b z : A) (x : A → K) (l p q w u v t c : K) :
    let U := rowValues l q u v t
    let V := colValues d p w c
    ((∀ i, agrees (rows i) (U i) ∧ link x (U i) (wires a b z i)) ∧
     (∀ j, agrees (cols d j) (V j)) ∧ ∀ i j, fits (table d i j) (dot (U i) (V j))) ↔
    x a + l = 0 ∧ 1 + l * p = 0 ∧ q + p = 0 ∧ q * w = 1 ∧ u * w = 1 ∧
      u * x b + v = 0 ∧ x z + t = 0 ∧
      (if d then v * c = 1 ∧ t * c = 1 else u * c + v = 1 ∧ c + t = 0) := by
  cases d <;>
    simp [Fin.forall_fin_succ, rows, cols, wires, rowValues, colValues, table, agrees, link,
      dot]
  all_goals
    constructor
    · rintro ⟨⟨h₁,h₆,h₇⟩, h₂, ⟨h₃,h₄⟩, ⟨h₅,h₈⟩, h₉⟩
      exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩
    · rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩
      exact ⟨⟨h₁,h₆,h₇⟩, h₂, ⟨h₃,h₄⟩, ⟨h₅,h₈⟩, h₉⟩

theorem operation (d : Bool) (a b z : A) :
    Expressible 7 (fun x : A → K => if d then quotient (x a) (x b) (x z)
      else subtract (x a) (x b) (x z)) := by
  refine ⟨Fin 4, Fin 3, inferInstance, inferInstance, rows, cols d, table d, wires a b z,
    by simp, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Fin.forall_fin_succ, rows, binaryPair]
  · cases d <;> simp [Fin.forall_fin_succ, cols, binaryPair]
  · cases d <;> simp [Fin.forall_fin_succ, table]
  · simp [Fin.forall_fin_succ, wires]
  · intro x
    constructor
    · cases d
      · rintro ⟨u,v,⟨l,p,q,w,hl,hp,hq,hw,hu,hv⟩,hz⟩
        refine ⟨rowValues l q u v (-(x z)), colValues false p w (x z),
          (check_table false a b z x l p q w u v _ _).mpr ?_⟩
        exact ⟨hl,hp,hq,hw,hu,hv,add_neg_cancel _,hz,add_neg_cancel _⟩
      · rintro ⟨u,v,c,t,⟨l,p,q,w,hl,hp,hq,hw,hu,hv⟩,hc,ht,hz⟩
        refine ⟨rowValues l q u v t, colValues true p w c,
          (check_table true a b z x l p q w u v t c).mpr ?_⟩
        exact ⟨hl,hp,hq,hw,hu,hv,hz,hc,ht⟩
    · rintro ⟨U,V,hU,hV,hT⟩
      obtain ⟨l,q,u,v,t,rfl⟩ := choose_rows U (fun i => (hU i).1)
      obtain ⟨p,w,c,rfl⟩ := choose_cols d V hV
      obtain ⟨hl,hp,hq,hw,hu,hv,hz,h⟩ :=
        (check_table d a b z x l p q w u v t c).mp ⟨hU,hV,hT⟩
      have hg : chain (x a) (x b) u v := ⟨l,p,q,w,hl,hp,hq,hw,hu,hv⟩
      cases d
      · change u * c + v = 1 ∧ c + t = 0 at h
        have he := add_right_cancel (h.2.trans hz.symm)
        exact ⟨u,v,hg,he ▸ h.1⟩
      · change v * c = 1 ∧ t * c = 1 at h
        exact ⟨u,v,c,t,hg,h.1,h.2,hz⟩

end Primitive

namespace Expressible

theorem sub (a b z : A) :
    Expressible 7 (fun x : A → K => subtract (x a) (x b) (x z)) :=
  Primitive.operation false a b z

theorem div (a b z : A) :
    Expressible 7 (fun x : A → K => quotient (x a) (x b) (x z)) :=
  Primitive.operation true a b z

theorem add_nonzero (a b z : A) :
    Expressible 17 (fun x : A → K => plus (x a) (x b) (x z)) := by
  have he : (fun x : A → K => plus (x a) (x b) (x z)) =
      (fun x => ∃ t o : K, o = 0 ∧ subtract (x a) o t ∧ subtract t (x b) (x z)) := by
    funext x
    simp [plus]
  rw [he]
  apply bind
  apply bind
  exact (const none 0 zero_bit).and ((sub (some (some a)) none (some none)).and
    (sub (some none) (some (some b)) (some (some z))))

theorem mul_nonzero (a b z : A) :
    Expressible 17 (fun x : A → K => times (x a) (x b) (x z)) := by
  have he : (fun x : A → K => times (x a) (x b) (x z)) =
      (fun x => ∃ t o : K, o = 1 ∧ quotient (x a) o t ∧ quotient t (x b) (x z)) := by
    funext x
    simp [times]
  rw [he]
  apply bind
  apply bind
  exact (const none 1 one_bit).and ((div (some (some a)) none (some none)).and
    (div (some none) (some (some b)) (some (some z))))

theorem sum (a b z : A) :
    Expressible 44 (fun x : A → K => sumGate (x a) (x b) (x z)) := by
  unfold sumGate
  refine' weaken ?_ ?_
  rotate_left
  · repeat' apply bind
    repeat' first | apply and | apply add_nonzero | apply sub
  · decide

theorem product (a b z : A) :
    Expressible 143 (fun x : A → K => productGate (x a) (x b) (x z)) := by
  unfold productGate
  refine' weaken ?_ ?_
  rotate_left
  · repeat' apply bind
    repeat' first | apply and | apply add_nonzero | apply mul_nonzero | apply sub
  · decide

theorem gate (h : ∃ t : K, t ≠ 0 ∧ t ≠ 1) (g : Gate A) :
    Expressible 143 (fun x : A → K => equation x g) := by
  cases g with
  | add a b z =>
    simp only [equation, ← sumGate_iff h]
    exact (sum a b z).weaken (by decide)
  | mul a b z =>
    simp only [equation, ← productGate_iff h]
    exact product a b z

theorem all_gates (h : ∃ t : K, t ≠ 0 ∧ t ≠ 1) (G : Finset (Gate A)) :
    Expressible (143 * G.card) (fun x : A → K => ∀ g ∈ G, equation x g) := by
  classical
  induction G using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_implies, implies_true, Finset.card_empty, mul_zero]
    exact trivial
  | insert g G hnot ih =>
    simp only [Finset.forall_mem_insert]
    exact ((gate h g).and ih).weaken (by rw [Finset.card_insert_of_notMem hnot]; omega)

end Expressible

/-- A single partial matrix encodes a finite set of addition and
multiplication gates over any field with more than two elements.
The scalar inputs and outputs can be pinned after the construction.
Binary pins give only binary prescribed entries. Apart from the two
pivot rows and columns and one column per wire, the total number of
rows and columns is at most 143 per gate. -/
theorem circuit [Fintype A] (h : ∃ t : K, t ≠ 0 ∧ t ≠ 1) (G : Finset (Gate A)) :
    Represented (143 * G.card) (fun x : A → K => ∀ g ∈ G, equation x g) :=
  (Expressible.all_gates h G).matrix

section Reverse

open Matrix Module

/-- In the reverse direction no pivot is needed. A partial matrix of
arbitrary shape is completable at rank at most two exactly when its
prescribed entries satisfy the quadratic factor equations below for
some choice of row and column vectors. -/
theorem ordinary_iff [Fintype R] [Fintype C] (P : Matrix R C (Option K)) :
    Completable P ↔ ∃ (u : R → Vec K) (v : C → Vec K),
      ∀ i j, fits (P i j) (dot (u i) (v j)) := by
  classical
  constructor
  · rintro ⟨A, hr, ha⟩
    let U := Submodule.span K (Set.range A.col)
    have h : finrank K U ≤ 2 := by
      rw [Matrix.rank_eq_finrank_span_cols] at hr
      exact hr
    let e := (finBasis K U).equivFun
    let L := U.subtype.comp (e.symm.toLinearMap.comp (LinearMap.funLeft K K (Fin.castLE h)))
    have lift (j : C) : ∃ w : Fin 2 → K, L w = A.col j := by
      let y : U := ⟨A.col j, Submodule.subset_span ⟨j,rfl⟩⟩
      obtain ⟨w, hw⟩ := (Fin.castLE_injective h).surjective_comp_right (e y)
      refine ⟨w, ?_⟩
      change (e.symm (w ∘ Fin.castLE h)).val = _
      change w ∘ Fin.castLE h = e y at hw
      rw [hw, e.symm_apply_apply]
    choose w hw using lift
    let u := fun i => (L ![1,0] i, L ![0,1] i)
    let v := fun j => (w j 0, w j 1)
    refine ⟨u, v, fun i j => ?_⟩
    have hd : w j 0 • ![1,0] + w j 1 • ![0,1] = w j := by
      funext k
      fin_cases k <;> simp
    have he : dot (u i) (v j) = A i j := by
      have eq := congrFun ((congrArg L hd).trans (hw j)) i
      simpa only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.col_apply, dot, u, v, mul_comm] using eq
    rw [he]
    exact ha i j
  · rintro ⟨u, v, h⟩
    let G := Matrix.of fun i j => coord (u i) j
    let B := Matrix.of fun i j => coord (v j) i
    refine ⟨G * B, (Matrix.rank_mul_le_left G B).trans ?_, fun i j => ?_⟩
    · simpa using Matrix.rank_le_card_width G
    · rw [Matrix.mul_apply, Fin.sum_univ_two]
      exact h i j

open scoped Classical

/-- Two coordinates per factor vector. Each matrix position uses the
last three wires for the two products and their sum. -/
abbrev Signal (R C : Type) := ((R ⊕ C) × Fin 2) ⊕ ((R × C) × Fin 3)

def positionGates (i : R) (j : C) : Fin 3 → Gate (Signal R C) :=
  ![.mul (.inl (.inl i,0)) (.inl (.inr j,0)) (.inr ((i,j),0)),
    .mul (.inl (.inl i,1)) (.inl (.inr j,1)) (.inr ((i,j),1)),
    .add (.inr ((i,j),0)) (.inr ((i,j),1)) (.inr ((i,j),2))]

noncomputable def factorGates (R C : Type) [Fintype R] [Fintype C] :
    Finset (Gate (Signal R C)) :=
  Finset.univ.image fun p : (R × C) × Fin 3 => positionGates p.1.1 p.1.2 p.2

def factorPins (P : Matrix R C (Option K)) : Signal R C → Option K
  | .inl _ => none
  | .inr ((i,j),k) => if k = 2 then P i j else none

theorem factor_count [Fintype R] [Fintype C] :
    (factorGates R C).card ≤ Fintype.card R * Fintype.card C * 3 := by
  unfold factorGates
  exact Finset.card_image_le.trans (by simp)

/-- Every partial matrix gives a circuit of at most three gates per entry.
The only pins are the original observed entries. -/
theorem factor_iff [Fintype R] [Fintype C] (P : Matrix R C (Option K)) :
    Completable P ↔ ∃ x : Signal R C → K,
      (∀ a, fits (factorPins P a) (x a)) ∧ ∀ g ∈ factorGates R C, equation x g := by
  rw [ordinary_iff]
  constructor
  · rintro ⟨u, v, h⟩
    let x : Signal R C → K :=
      Sum.elim (fun p => coord (Sum.elim u v p.1) p.2)
        (fun p => ![(u p.1.1).1 * (v p.1.2).1, (u p.1.1).2 * (v p.1.2).2,
          dot (u p.1.1) (v p.1.2)] p.2)
    refine ⟨x, ?_, ?_⟩
    · rintro (p | ⟨⟨i,j⟩,k⟩)
      · exact fits_none _
      · fin_cases k
        · exact fits_none _
        · exact fits_none _
        · exact h i j
    · intro g hg
      obtain ⟨⟨⟨i,j⟩,k⟩, _, rfl⟩ := Finset.mem_image.mp hg
      fin_cases k <;> rfl
  · rintro ⟨x, hp, he⟩
    refine ⟨fun i => (x (.inl (.inl i,0)), x (.inl (.inl i,1))),
      fun j => (x (.inl (.inr j,0)), x (.inl (.inr j,1))), fun i j => ?_⟩
    have h (k : Fin 3) : equation x (positionGates i j k) :=
      he _ (Finset.mem_image.mpr ⟨((i,j),k), Finset.mem_univ _, rfl⟩)
    have h₀ : x (.inr ((i,j),0)) = x (.inl (.inl i,0)) * x (.inl (.inr j,0)) := h 0
    have h₁ : x (.inr ((i,j),1)) = x (.inl (.inl i,1)) * x (.inl (.inr j,1)) := h 1
    have h₂ : x (.inr ((i,j),2)) = x (.inr ((i,j),0)) + x (.inr ((i,j),1)) := h 2
    have hv : fits (P i j) (x (.inr ((i,j),2))) := hp (.inr ((i,j),2))
    rw [h₂, h₀, h₁] at hv
    exact hv

end Reverse

end RankTwoCircuits
