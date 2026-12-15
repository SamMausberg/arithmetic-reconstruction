import Arithmetic.Bases.Exceptional.RotaBlockFive
import Arithmetic.Bases.Exceptional.RotaBlockFour

/-! Closing the ranks under sums and extracting ordinary and universal arrangements. -/
noncomputable section
namespace Rota.Block
open Matrix
open scoped Classical
variable {I J H K : Type*} [Field K]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]

open Set
variable {P : Type*} [Fintype P] {known : P → Prop} {k : ℕ}

variable {n : ℕ}

def AllThree (n : ℕ) (K : Type*) [Field K] :=
  Case (Fin n) K (fun _ : Fin 3 => True)

def Universal (n : ℕ) (K : Type*) [Field K] :=
  Case (Fin n) K twoKnown

theorem all_of_four (h4 : Universal 4 K) {n : ℕ} (hn : 3 ≤ n) : AllThree n K := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn3 : n = 3
    · subst n; exact rank_three
    by_cases hn4 : n = 4
    · subst n; exact Case.given h4
    by_cases hn5 : n = 5
    · subst n; exact Case.given rank_five
    have h := Case.add (ih (n-3) (by omega) (by omega)) rank_three
    rwa [Nat.sub_add_cancel hn] at h

def covered (n : ℕ) : Prop := n = 4 ∨ n = 5 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ 12 ≤ n

theorem large_of_four (h4 : Universal 4 K) (hn : covered n) : Universal n K := by
  have h5 : Universal 5 K := rank_five
  have h8 : Universal 8 K := Case.add h4 h4
  have h9 : Universal 9 K := Case.add h4 h5
  have h10 : Universal 10 K := Case.add h5 h5
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases hn with rfl|rfl|rfl|rfl|rfl|hn
    · exact h4
    · exact h5
    · exact h8
    · exact h9
    · exact h10
    by_cases hn' : n = 15
    · subst n; exact Case.add h10 h5
    have h := Case.add (ih (n-4) (by omega) (by unfold covered; omega)) h4
    rwa [Nat.sub_add_cancel (show 4 ≤ n by omega)] at h

abbrev Rows (n : ℕ) (K : Type*) := Fin (n-3) → Sq (Fin n) K

theorem AllThree.arrange (h : AllThree n K) (hn : 3 ≤ n)
    (E : Sq (Fin n) K) (he : E.det ≠ 0)
    (U : Rows n K) (hu : ∀ a, Copies E (U a))
    (X : Fin 3 → Sq (Fin n) K) (hx : ∀ a, (X a).det ≠ 0) :
    ∃ (w : Fin (n-3) → Equiv.Perm (Fin n)) (p : Fin 3 → Equiv.Perm (Fin n)),
      Layout U X w p := by
  have hc : Fintype.card (Fin n) = n-3+Fintype.card (Fin 3) := by
    simp only [Fintype.card_fin,Nat.sub_add_cancel hn]
  obtain ⟨w,p,hp⟩ := Case.realize h he hc U hu X hx
  obtain ⟨q,_,hq⟩ := hp X hx (fun _ _ => rfl)
  exact ⟨w,q,hq⟩

theorem Universal.arrange (h : Universal n K) (hn : 3 ≤ n)
    (E : Sq (Fin n) K) (he : E.det ≠ 0)
    (U : Rows n K) (hu : ∀ a, Copies E (U a))
    (X Y : Sq (Fin n) K) (hx : X.det ≠ 0) (hy : Y.det ≠ 0) :
    ∃ (w : Fin (n-3) → Equiv.Perm (Fin n)) (s t : Equiv.Perm (Fin n)),
      ∀ Z : Sq (Fin n) K, Z.det ≠ 0 → ∃ u : Equiv.Perm (Fin n),
        Layout U ![X,Y,Z] w ![s,t,u] := by
  have hc : Fintype.card (Fin n) = n-3+Fintype.card (Fin 3) := by
    simp only [Fintype.card_fin,Nat.sub_add_cancel hn]
  have hb (Z : Sq (Fin n) K) (hz : Z.det ≠ 0) (i : Fin 3) :
      (![X,Y,Z] i).det ≠ 0 := by
    fin_cases i
    · exact hx
    · exact hy
    exact hz
  obtain ⟨w,p,hp⟩ := Case.realize h he hc U hu _ (hb X hx)
  refine ⟨w,p 0,p 1,?_⟩
  intro Z hz
  obtain ⟨q,hq,hl⟩ := hp _ (hb Z hz) (by
    intro a ha
    fin_cases a
    · rfl
    · rfl
    exact (ha rfl).elim)
  have heq : ![p 0,p 1,q 2] = q := by
    funext i
    fin_cases i
    · exact (hq 0 (by unfold twoKnown; decide)).symm
    · exact (hq 1 (by unfold twoKnown; decide)).symm
    rfl
  exact ⟨q 2,by rwa [heq]⟩

end Rota.Block
