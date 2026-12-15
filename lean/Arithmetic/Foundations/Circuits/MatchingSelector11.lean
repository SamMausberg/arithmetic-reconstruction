import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Bool.Basic

/-! The three selectors in the restriction to the disjunction of independent
matching instances. A part has m+1 vertices before copying, with A the type of
copy indices. A true bit means the dummy, rather than the real copy, was used. -/
namespace MatchingSelector

variable {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ}

abbrev Positions (m : ℕ) := Fin (m + 1)

/-- The first condition counts the two possible incidences at each cyclic
connector except the wraparound one, which will be redundant. At a fixed i
the second condition counts the remaining dummies. In the adjacent-pair
version, existence and uniqueness given this count use the clause filling lemma. -/
def valid (x : Positions m → A → Bool) : Prop :=
  (∀ (i : Fin m) (a : A), (x i.castSucc a).toNat + (!(x i.succ a)).toNat = 1) ∧
  ∀ i, (Finset.univ.filter (fun a => x i a = false)).card + 1 = Fintype.card A

private theorem same (u v : Bool) (h : u.toNat + (!v).toNat = 1) : u = v := by
  cases u <;> cases v <;> simp_all

/-- Every admissible selector leaves one common index free at every vertex.
Every index can occur. -/
theorem selected (x : Positions m → A → Bool) :
    valid x ↔ ∃ a, ∀ i b, x i b = decide (b = a) := by
  constructor
  · rintro ⟨hc, hf⟩
    have const (i : Positions m) (b : A) : x i b = x 0 b := by
      induction i using Fin.induction with
      | zero => rfl
      | succ j ih => exact (same _ _ (hc j b)).symm.trans ih
    let free := Finset.univ.filter (fun a => x 0 a = true)
    have part : free.card + (Finset.univ.filter (fun a => x 0 a = false)).card =
        Fintype.card A := by
      simpa [free] using
        Finset.filter_card_add_filter_neg_card_eq_card (s := Finset.univ) (fun a => x 0 a = true)
    have one : free.card = 1 := by have := hf 0; omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp one
    refine ⟨a, ?_⟩
    intro i b
    rw [const i b]
    have mem : (b ∈ free) ↔ b = a := by rw [ha]; simp
    simp [free] at mem
    by_cases hb : b = a
    · rw [mem.mpr hb]; simp [hb]
    · have : x 0 b ≠ true := fun h => hb (mem.mp h)
      simp [hb, Bool.eq_false_iff.mpr this]
  · rintro ⟨a, h⟩
    constructor
    · intro i b
      rw [h, h]
      cases decide (b = a) <;> rfl
    · intro i
      have hu : (Finset.univ.filter (fun b => x i b = true)).card = 1 := by
        apply Finset.card_eq_one.mpr
        refine ⟨a, ?_⟩
        ext b
        simp [h]
      have hf := Finset.filter_card_add_filter_neg_card_eq_card (s := Finset.univ)
        (fun b => x i b = true)
      rw [hu, Nat.add_comm] at hf
      simpa using hf

def perfect (e : Positions m → Positions m → Positions m → Prop) : Prop :=
  ∃ f g : Positions m → Positions m, Function.Bijective f ∧ Function.Bijective g ∧
    ∀ i, e i (f i) (g i)

/-- After the internal pairs, the free real copies are to be matched. The
bijections record their original vertices. -/
def assembled (e : A → A → A → Positions m → Positions m → Positions m → Prop) : Prop :=
  ∃ x y z : Positions m → A → Bool, valid x ∧ valid y ∧ valid z ∧
    perfect (fun i j k => ∃ a b c, x i a = true ∧ y j b = true ∧ z k c = true ∧
      e a b c i j k)

theorem disjunction (e : A → A → A → Positions m → Positions m → Positions m → Prop) :
    assembled e ↔ ∃ a b c, perfect (e a b c) := by
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, f, g, hf, hg, he⟩
    obtain ⟨a, ha⟩ := (selected x).mp hx
    obtain ⟨b, hb⟩ := (selected y).mp hy
    obtain ⟨c, hc⟩ := (selected z).mp hz
    refine ⟨a, b, c, f, g, hf, hg, ?_⟩
    intro i
    simpa [ha, hb, hc] using he i
  · rintro ⟨a, b, c, f, g, hf, hg, he⟩
    let pick (d : A) (_ : Positions m) (b : A) := decide (b = d)
    have hp (d : A) : valid (pick d) := (selected _).mpr ⟨d, fun _ _ => rfl⟩
    refine ⟨pick a, pick b, pick c, hp a, hp b, hp c, f, g, hf, hg, ?_⟩
    intro i
    exact ⟨a, b, c, by simp [pick], by simp [pick], by simp [pick], he i⟩

end MatchingSelector
