import Arithmetic.Rank.Profiles.RootScheme
import Arithmetic.Rank.Circuits.Amplify

/-!
# A finite family of bilinear tests and its graph
-/
namespace RankGap.Decoder

open Module Transfer
noncomputable section

/-- A board has row and column schemes using common axes. A tested
pair has vanishing dot product. Each observation uses a separate axis
read by a single dedicated row and a single dedicated column. -/
structure Board (Γ I U J σ : Type*) where
  row : U → Scheme I Γ
  col : J → Scheme I Γ
  check : U → J → Prop
  apartRow : ∀ u v, (row u).tag (col v).hub = .empty
  apartCol : ∀ u v, (col v).tag (row u).hub = .empty
  spot : σ → I
  spot_inj : Function.Injective spot
  reader : σ → U
  writer : σ → J
  output : σ → Γ
  rowRead : ∀ i, (row (reader i)).tag (spot i) = .term false (some (output i))
  colRead : ∀ i, (col (writer i)).tag (spot i) = .term false (some (output i))
  rowOff : ∀ i j, i ≠ j → (row (reader i)).tag (spot j) = .empty
  colOff : ∀ i j, i ≠ j → (col (writer i)).tag (spot j) = .empty

abbrev Private (I U J : Type*) := RigNode I ⊕ U ⊕ J

namespace Board

variable {Γ I U J σ : Type*} (B : Board Γ I U J σ)

def Adj : Private I U J → Private I U J → Prop
  | .inl x, .inl y => (rigGraph I).Adj x y
  | .inl x, .inr (.inl u) => ¬ (B.row u).Ban false x
  | .inr (.inl u), .inl x => ¬ (B.row u).Ban false x
  | .inl x, .inr (.inr v) => ¬ (B.col v).Ban true x
  | .inr (.inr v), .inl x => ¬ (B.col v).Ban true x
  | .inr (.inl u), .inr (.inl u') => u ≠ u'
  | .inr (.inr v), .inr (.inr v') => v ≠ v'
  | .inr (.inl u), .inr (.inr v) => ¬ B.check u v
  | .inr (.inr v), .inr (.inl u) => ¬ B.check u v

def graph : SimpleGraph (Private I U J) where
  Adj := B.Adj
  symm := by
    rintro (x|u|v) (y|s|t) h
    · exact (rigGraph I).symm h
    · exact h
    · exact h
    · exact h
    · exact Ne.symm h
    · exact h
    · exact h
    · exact h
    · exact Ne.symm h
  loopless := by
    rintro (x|u|v)
    · exact (rigGraph I).loopless x
    · exact fun h => h rfl
    · exact fun h => h rfl

def test : Private I U J → Prop
  | .inl (.anchor none) => True
  | .inl (.anchor (some i)) => i ∉ Set.range B.spot
  | .inl _ => False
  | .inr (.inl u) => u ∈ Set.range B.reader
  | .inr (.inr v) => v ∈ Set.range B.writer

variable [Fintype I] {A : Type*} [Ring A]

def dot (X : U → Γ → A) (Y : J → Γ → A) (u : U) (v : J) : A :=
  ∑ i, ((B.row u).tag i).row (X u) * ((B.col v).tag i).col (Y v)

def Sat (X : U → Γ → A) (Y : J → Γ → A) : Prop :=
  ∀ u v, B.check u v → B.dot X Y u v = 0

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def Approx (X : U → Γ → End K V) (Y : J → Γ → End K V) (e : ℕ) : Prop :=
  ∀ u v, B.check u v → rk (B.dot X Y u v) ≤ e

def baseline (I : Type*) [Fintype I] (N : ℕ) := Fintype.card (Option I) * N

end Board
end
end RankGap.Decoder
