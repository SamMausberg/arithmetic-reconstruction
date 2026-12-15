import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity

/-!
# A tripartite graph interface for triangle decomposition

A cyclic orientation keeps the three cross-degree conditions symmetric.
Triangle decompositions are simple ternary relations.
-/
noncomputable section
open scoped Classical
namespace Rota.Triangle

structure Graph (A B C : Type*) where
  ab : A → B → Prop
  bc : B → C → Prop
  ca : C → A → Prop

namespace Graph
variable {A B C : Type*} (G : Graph A B C)

def da (a : A) := {b | G.ab a b}.ncard
def db (b : B) := {c | G.bc b c}.ncard
def dc (c : C) := {a | G.ca c a}.ncard

structure Balanced : Prop where
  a : ∀ a, G.da a = {c | G.ca c a}.ncard
  b : ∀ b, G.db b = {a | G.ab a b}.ncard
  c : ∀ c, G.dc c = {b | G.bc b c}.ncard

structure Dense (n d : ℕ) : Prop where
  a : ∀ a, n ≤ G.da a + d
  b : ∀ b, n ≤ G.db b + d
  c : ∀ c, n ≤ G.dc c + d

structure Covers (Q : A → B → C → Prop) : Prop where
  edges : ∀ a b c, Q a b c → G.ab a b ∧ G.bc b c ∧ G.ca c a
  ab : ∀ a b, G.ab a b → ∃! c, Q a b c
  bc : ∀ b c, G.bc b c → ∃! a, Q a b c
  ca : ∀ c a, G.ca c a → ∃! b, Q a b c

def Decomp := ∃ Q : A → B → C → Prop, G.Covers Q

def rotate : Graph B C A := ⟨G.bc,G.ca,G.ab⟩

lemma Balanced.rotate {G : Graph A B C} (h : G.Balanced) : G.rotate.Balanced :=
  ⟨h.b,h.c,h.a⟩

lemma Dense.rotate {G : Graph A B C} {n d : ℕ} (h : G.Dense n d) : G.rotate.Dense n d :=
  ⟨h.b,h.c,h.a⟩

lemma Decomp.rotate {G : Graph A B C} (h : G.Decomp) : G.rotate.Decomp := by
  obtain ⟨Q,hQ⟩ := h
  refine ⟨fun b c a ↦ Q a b c,?_,hQ.bc,hQ.ca,hQ.ab⟩
  intro b c a h
  obtain ⟨ha,hb,hc⟩ := hQ.edges _ _ _ h
  exact ⟨hb,hc,ha⟩

def pull {X Y Z : Type*} (a : X → A) (b : Y → B) (c : Z → C) : Graph X Y Z :=
  ⟨fun x y ↦ G.ab (a x) (b y),fun y z ↦ G.bc (b y) (c z),fun z x ↦ G.ca (c z) (a x)⟩

lemma Decomp.pull {X Y Z : Type*} {G : Graph A B C} (h : G.Decomp)
    (a : X ≃ A) (b : Y ≃ B) (c : Z ≃ C) : (G.pull a b c).Decomp := by
  obtain ⟨Q,hQ⟩ := h
  refine ⟨fun x y z ↦ Q (a x) (b y) (c z),fun _ _ _ ↦ hQ.edges _ _ _,?_,?_,?_⟩
  · intro x y h
    obtain ⟨v,hv,hu⟩ := hQ.ab _ _ h
    exact ⟨c.symm v,by simpa,fun z hz ↦ c.injective ((hu _ hz).trans (c.apply_symm_apply v).symm)⟩
  · intro y z h
    obtain ⟨v,hv,hu⟩ := hQ.bc _ _ h
    exact ⟨a.symm v,by simpa,fun x hx ↦ a.injective ((hu _ hx).trans (a.apply_symm_apply v).symm)⟩
  · intro z x h
    obtain ⟨v,hv,hu⟩ := hQ.ca _ _ h
    exact ⟨b.symm v,by simpa,fun y hy ↦ b.injective ((hu _ hy).trans (b.apply_symm_apply v).symm)⟩

lemma decomp_of_pull {X Y Z : Type*} {G : Graph A B C}
    (a : X ≃ A) (b : Y ≃ B) (c : Z ≃ C) (h : (G.pull a b c).Decomp) : G.Decomp := by
  have he : (G.pull a b c).pull a.symm b.symm c.symm = G := by
    cases G
    simp [pull]
  rw [← he]
  exact h.pull _ _ _

lemma pull_count {X : Type*} (a : X ≃ A) (P : A → Prop) :
    {x | P (a x)}.ncard = {y | P y}.ncard := by
  have he : a '' {x | P (a x)} = {y | P y} := by
    ext y
    exact ⟨fun ⟨_,h,hx⟩ ↦ hx ▸ h,fun h ↦ ⟨a.symm y,by simpa using h,a.apply_symm_apply y⟩⟩
  exact (Set.ncard_image_of_injective _ a.injective).symm.trans (congrArg Set.ncard he)

lemma Balanced.pull {X Y Z : Type*} {G : Graph A B C} (h : G.Balanced)
    (a : X ≃ A) (b : Y ≃ B) (c : Z ≃ C) : (G.pull a b c).Balanced := by
  constructor
  · intro x
    exact (pull_count b (G.ab (a x))).trans ((h.a _).trans
      (pull_count c (fun z ↦ G.ca z (a x))).symm)
  · intro y
    exact (pull_count c (G.bc (b y))).trans ((h.b _).trans
      (pull_count a (fun x ↦ G.ab x (b y))).symm)
  · intro z
    exact (pull_count a (G.ca (c z))).trans ((h.c _).trans
      (pull_count b (fun y ↦ G.bc y (c z))).symm)

lemma Dense.pull {X Y Z : Type*} {G : Graph A B C} {n d : ℕ} (h : G.Dense n d)
    (a : X ≃ A) (b : Y ≃ B) (c : Z ≃ C) : (G.pull a b c).Dense n d := by
  constructor
  · intro x
    exact (h.a _).trans_eq (congrArg (· + d) (pull_count b (G.ab (a x))).symm)
  · intro y
    exact (h.b _).trans_eq (congrArg (· + d) (pull_count c (G.bc (b y))).symm)
  · intro z
    exact (h.c _).trans_eq (congrArg (· + d) (pull_count a (G.ca (c z))).symm)

end Graph

/-- The elementary even-order triangle theorem. -/
def EvenAssertion : Prop :=
  ∀ n d : ℕ, Even n → 10^7 ≤ n → 150000000*d ≤ n →
    ∀ G : Graph (Fin n) (Fin n) (Fin n), G.Balanced → G.Dense n d → G.Decomp

end Rota.Triangle
