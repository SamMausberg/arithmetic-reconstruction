import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.ModEq

/-! The exact-one and parity gadgets used in the conversion to triples. -/
namespace MarkedGadgets

def one (x y z : Bool) : Prop := x.toNat + y.toNat + z.toNat = 1

/-- For any inputs the three clauses uniquely determine the output and all
three auxiliary bits of the conjunction gate. -/
theorem and_clauses (x y z a b c : Bool) :
    one (!x) z a ∧ one (!y) z b ∧ one a b c ↔
    z = (x && y) ∧ a = (x && !y) ∧ b = (y && !x) ∧ c = (x == y) := by
  unfold one
  decide +revert

/-- A private vertex has two candidate incidences, labelled by x and ¬y.
Either kind of degree test at that vertex copies the bit. -/
theorem copy (x y : Bool) :
    (x.toNat + (!y).toNat = 1 ↔ x = y) ∧
    ((x.toNat + (!y).toNat) % 2 = 1 ↔ x = y) := by
  decide +revert

/-- The successive choices in a variable cycle, or in a list option,
agree as soon as each consecutive pair passes the parity test. -/
theorem wire (x : ℕ → Bool) (d : ℕ)
    (h : ∀ i < d, (x i).toNat + (!(x (i+1))).toNat ≡ 1 [MOD 2]) :
    ∀ i ≤ d, x i = x 0 := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have he : (x i).toNat + (!(x (i+1))).toNat ≡ 1 [MOD 2] := h i hi
    exact ((copy _ _).2.mp he).symm.trans (ih (by omega))

def ones : List Bool → ℕ
  | [] => 0
  | t :: ts => t.toNat + ones ts

/-- A filler between positions i and i+1 picks the false token on the
right if d_i is true, the one on the left otherwise. The fictitious boundary
choices are d_0 = false and d_k = true. Covering position i once is equivalent
to t_i + d_{i-1} = d_i. The final true bit in ds records the right boundary. -/
def fills : Bool → List Bool → List Bool → Prop
  | u, [], ds => u = true ∧ ds = []
  | _, _ :: _, [] => False
  | u, t :: ts, d :: ds => t.toNat + u.toNat = d.toNat ∧ fills d ts ds

theorem fills_sum (u : Bool) (ts ds : List Bool) (h : fills u ts ds) :
    u.toNat + ones ts = 1 := by
  induction ts generalizing u ds with
  | nil =>
    simp only [fills] at h
    simp [ones, h.1]
  | cons t ts ih =>
    cases ds with
    | nil => exact False.elim h
    | cons d ds =>
      rw [fills] at h
      have h' := ih d ds h.2
      rw [ones]
      omega

theorem fills_unique (u : Bool) (ts ds es : List Bool)
    (hd : fills u ts ds) (he : fills u ts es) : ds = es := by
  induction ts generalizing u ds es with
  | nil =>
    simp only [fills] at hd he
    exact hd.2.trans he.2.symm
  | cons t ts ih =>
    cases ds with
    | nil => exact False.elim hd
    | cons d ds =>
      cases es with
      | nil => exact False.elim he
      | cons e es =>
        rw [fills] at hd he
        have hv : d.toNat = e.toNat := hd.1.symm.trans he.1
        have hde : d = e := by cases d <;> cases e <;> simp_all
        subst e
        rw [ih d ds es hd.2 he.2]

theorem fills_exists (u : Bool) (ts : List Bool) (h : u.toNat + ones ts = 1) :
    ∃ ds, fills u ts ds := by
  induction ts generalizing u with
  | nil =>
    refine ⟨[], ?_⟩
    cases u <;> simp_all [ones, fills]
  | cons t ts ih =>
    rw [ones] at h
    have hbit : ∃ d : Bool, t.toNat + u.toNat = d.toNat := by
      by_cases hz : t.toNat + u.toNat = 0
      · exact ⟨false, hz⟩
      · exact ⟨true, by change t.toNat + u.toNat = 1; omega⟩
    obtain ⟨d, hd⟩ := hbit
    obtain ⟨ds, hs⟩ := ih d (by omega)
    exact ⟨d :: ds, by rw [fills]; exact ⟨hd, hs⟩⟩

/-- A clause has a unique filling exactly when one literal is true.
The statement holds in every arity. -/
theorem clause_exact (ts : List Bool) :
    (∃! ds, fills false ts ds) ↔ ones ts = 1 := by
  constructor
  · rintro ⟨ds, hd, _⟩
    simpa using fills_sum false ts ds hd
  · intro h
    obtain ⟨ds, hd⟩ := fills_exists false ts (by simpa using h)
    exact ⟨ds, hd, fun es he => fills_unique false ts es ds he hd⟩

end MarkedGadgets
