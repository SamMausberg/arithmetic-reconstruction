import Arithmetic.Rank.Rational.KneserRigid

/-!
# Changing a denominator using overlapping Kneser graphs

Each forbidden edge lies in a private triple. Singleton contexts also
take care of vertices with no forbidden neighbours. Only the actual
m-sets occurring in at least one context are vertices.
-/
namespace RankGap.Kneser.Lift
open Finset Module Transfer Graph922
noncomputable section
open scoped Classical

abbrev Token (α : Type*) (f : ℕ) := Fin f ⊕ α ⊕ α ⊕ α × α
variable {α : Type*} [DecidableEq α] {f m : ℕ}
def fill (i : Fin f) : Token α f := .inl i
def core (i : α) : Token α f := .inr (.inl i)
def spare (i : α) : Token α f := .inr (.inr (.inl i))
def last (i j : α) : Token α f := .inr (.inr (.inr (i,j)))
def second (i j : α) : Token α f := if i=j then spare i else core j

def ground (α : Type*) [DecidableEq α] (f : ℕ) : Finset (Token α f) :=
  univ.image fill

def bag (f : ℕ) (i j : α) :=
  insert (core i) (insert (second i j) (insert (last i j) (ground α f)))

theorem ground_card : (ground α f).card = f := by
  rw [ground,card_image_of_injective _ (show Function.Injective (fill (α:=α)) from
    fun i j h => Sum.inl.inj h),card_univ,Fintype.card_fin]

theorem bag_card (f : ℕ) (i j : α) : (bag f i j).card = f+3 := by
  have hx : (core (f:=f) i) ≠ second i j := by
    unfold second
    split <;> simp_all [spare,core]
  have h₁ : last i j ∉ ground α f := by simp [last,ground,fill]
  have h₂ : second i j ∉ insert (last i j) (ground α f) := by
    unfold second
    split <;> simp [core,spare,ground,fill,last]
  have h₃ : core i ∉ insert (second i j) (insert (last i j) (ground α f)) := by
    simp only [mem_insert, hx, false_or]
    simp [core,last,ground,fill]
  rw [bag,card_insert_of_notMem h₃,card_insert_of_notMem h₂,
    card_insert_of_notMem h₁,ground_card]

theorem ground_sub (f : ℕ) (i j : α) : ground α f ⊆ bag f i j :=
  (subset_insert _ _).trans ((subset_insert _ _).trans (subset_insert _ _))

theorem core_first (f : ℕ) (i j : α) : core i ∈ bag f i j := mem_insert_self _ _

theorem core_second (f : ℕ) (i j : α) : core j ∈ bag f i j := by
  by_cases h : i = j
  · subst j; exact core_first _ _ _
  simp [bag,second,h]

variable (G : SimpleGraph α)
def valid (i j : α) := i = j ∨ (i ≠ j ∧ ¬G.Adj i j)

def live (f m : ℕ) (A : Finset (Token α f)) : Prop :=
  ∃ i j, valid G i j ∧ Good (bag f i j) m A

abbrev Node (G : SimpleGraph α) (f m : ℕ) := {A // live G f m A}

instance nodes [Fintype α] (G : SimpleGraph α) (f m : ℕ) : Fintype (Node G f m) :=
  inferInstanceAs (Fintype {A // live G f m A})

def graph (G : SimpleGraph α) (f m : ℕ) : SimpleGraph (Node G f m) where
  Adj A B := A ≠ B ∧ ¬∃ i j, valid G i j ∧ Good (bag f i j) m A.val ∧
      Good (bag f i j) m B.val ∧ Disjoint A.val B.val
  symm := by
    rintro a b ⟨h,h'⟩
    refine ⟨Ne.symm h,?_⟩
    rintro ⟨i,j,hv,hb,ha,hd⟩
    exact h' ⟨i,j,hv,ha,hb,hd.symm⟩
  loopless := fun _ h => h.1 rfl

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {N : ℕ} {G} (v : Node G f m → Vertex K (Fin N → K) W)

def read (A : Finset (Token α f)) : End K W :=
  if h : live G f m A then (v ⟨A,h⟩).P else 0

theorem at_bag [FiniteDimensional K W] (hv : Matches (graph G f m) v)
    (hm : 0 < m) {i j : α} (hij : valid G i j) :
    Family (bag f i j) m N (read v) := by
  have he (A) (ha : Good (bag f i j) m A) : live G f m A := ⟨_,_,hij,ha⟩
  refine ⟨?_,?_,?_⟩
  · intro A ha
    rw [read,dif_pos (he _ ha)]
    exact Vertex.P_id _
  · intro A ha
    rw [read,dif_pos (he _ ha),rk_vertex,finrank_pi,Fintype.card_fin]
  intro A B ha hb hd
  rw [read,read,dif_pos (he _ ha),dif_pos (he _ hb)]
  apply Vertex.P_zero
  apply hv
  · intro h
    have hab : A = B := congrArg Subtype.val h
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by rw [ha.2]; exact hm)
    exact disjoint_left.mp hd hx (hab ▸ hx)
  exact fun hg => hg.2 ⟨i,j,hij,ha,hb,hd⟩

variable [Fintype α] [Nonempty α]

theorem lower {r : ℕ} (hm : 0 < m) (ht : 2*m < f+3)
    (h : r ∈ rankSet K (graph G f m) N) : (f+3)*N ≤ m*r := by
  obtain ⟨i⟩ := (inferInstance : Nonempty α)
  obtain ⟨A,ha,rfl⟩ := h
  have hf := at_bag _ (factor_matches A ha) hm
    (show valid G i i from Or.inl rfl)
  have hl := hf.lower hm (by rw [bag_card]; exact ht)
  rwa [bag_card,factor_size] at hl

end
end RankGap.Kneser.Lift
