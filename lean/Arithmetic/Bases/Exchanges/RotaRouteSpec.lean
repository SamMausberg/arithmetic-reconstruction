import Arithmetic.Bases.Exchanges.RotaTreeFour
import Arithmetic.Bases.Exchanges.RotaTreeStep

/-! Local data for executing four-child request trees. -/
noncomputable section
namespace Rota.Girth.Four
open Set Matroid Pivot

variable {α ι : Type*}

/-- A face is sparse for the four-child route if at most a quarter
of the labels would meet it, with strict inequality. -/
def thin (n : ℕ) (H : Set α) : Prop := 4*H.ncard < n^2

def flex (M : Matroid α) (X : ι → ι → α) (n : ℕ) (j i : ι) : Prop :=
  Pivot.active M X j i ∨ thin n (Pivot.face M X j i)

def mark (M : Matroid α) (X : ι → ι → α) (P : ι → ι → Prop) (n : ℕ)
    (j : ι) (o : Option ι) : Prop :=
  Pivot.request M X P j o ∧ ¬ thin n (Pivot.screen M X j o)

structure Entry (M : Matroid α) (X Y : ι → ι → α) (j r t : ι) : Prop where
  same : ∀ k, k ≠ r → k ≠ t → Y k j = X k j
  anchor : ∀ k, k ≠ r → k ≠ t → ¬ active M Y j k →
    ¬ active M X j k ∧ face M Y j k ⊆ face M X j k

/-- For each donor, a decrease in rank is by exactly one and
presents an admissible repair request. -/
structure Debt (M : Matroid α) (P : ι → ι → Prop) (X Y Z : ι → ι → α)
    (l i s : ι) : Prop where
  loss : rk M (col Z l) < rk M (col Y l) →
    rk M (col Z l) + 1 = rk M (col Y l) ∧ ¬ M.IsBase (col Z l) ∧
    Entry M X Z l i s ∧ request M X P l (some i) ∧
    M.closure (col Z l) ⊆ screen M X l (some i)

variable [Fintype ι]

def Win4 (M : Matroid α) (Y Z : ι → ι → α) (j : ι) (T : Set ι) : Prop :=
  Win M Y Z j T ∧ (score M Y = score M Z → ∀ k ∈ T, Z k j = Y k j)

structure Step (M : Matroid α) (c : α → ι) (P : ι → ι → Prop)
    (Good : (ι → ι → α) → Prop) (X Y Z : ι → ι → α) (S T : Set ι)
    (j i l m m' s : ι) : Prop where
  safe : Safe c P S {j,l,m,m'} Y Z
  good : Good Z
  gain : Gain M Y Z j T
  preserve : ∀ k ∈ T, Z k j = Y k j
  score_eq : score M Z + rk M (col Y j) + rk M (col Y l) + rk M (col Y m) + rk M (col Y m') =
    score M Y + rk M (col Z j) + rk M (col Z l) + rk M (col Z m) + rk M (col Z m')
  first : Debt M P X Y Z l i s
  second : Debt M P X Y Z m i i
  third : Debt M P X Y Z m' s s

structure Support (M : Matroid α) (c : α → ι) (P : ι → ι → Prop)
    (Good : (ι → ι → α) → Prop) (X : ι → ι → α) (n : ℕ)
    (L : ι → Option ι → Set (ι × ι)) (R : Routes ι) : Prop where
  fan : Fan n (mark M X P n) L R
  free : ∀ {j o i l}, mark M X P n j o → (i,l) ∈ L j o → ¬ P i j
  leaf : ∀ {Y : ι → ι → α} {S T : Set ι} {j : ι} {H : Set α},
    Layout c Y → Good Y → fixes X P Y → S.ncard ≤ n/100 → j ∈ S →
    ¬ M.IsBase (col Y j) → (∀ k ∈ T, ¬ active M Y j k) →
    Aim M Y j T H → thin n H →
    ∃ U, Safe c P S {j} Y U ∧ Good U ∧ Win4 M Y U j T
  spend : ∀ {Y : ι → ι → α} {S T : Set ι} {j i l m m' : ι} {o : Option ι},
    mark M X P n j o → (i,l) ∈ L j o → m ∈ R.more j i l → m' ∈ R.last j i l m →
    Layout c Y → Good Y → fixes X P Y →
    (∀ k, Y k l = X k l) → (∀ k, Y k m = X k m) → (∀ k, Y k m' = X k m') →
    Y i j = X i j → active M Y j i →
    (∀ k ∈ T, ¬ active M Y j k) → (∀ k ∈ T, Y k j = X k j) →
    Aim M Y j T (screen M X j o) →
    ∃ Z, Step M c P Good X Y Z S T j i l m m' (R.aux j i l m)

end Rota.Girth.Four
