import Arithmetic.Rank.Ternary.TriCodeMatrix

/-! Exact enumeration of equation indices for both variants of the circuit. -/
namespace RankUniversal.Graphs.Three
open RankGap.Ternary RankGap.Graph922 Postfix

variable (s : Instance)

def rawIndex : Raw.Index (matrix s) → ℕ :=
  Sum.elim (pieceName s) (testName s)

def switchIndex : Compile.Index (matrix s) → ℕ :=
  Sum.elim (pieceName s) (Sum.elim (testName s) special)

theorem address_eq (p q : Place s) : address (coords s p) = address (coords s q) ↔ p = q := by
  rcases p with ⟨i,j⟩
  rcases q with ⟨a,b⟩
  simp [address,coords,Nat.pair_eq_pair,Fin.ext_iff]

theorem piece_eq (u v : Pieces s) :
    Nat.pair (address (coords s u.1)) u.2.val = Nat.pair (address (coords s v.1)) v.2.val ↔
      u = v := by
  refine ⟨?_,by rintro rfl; rfl⟩
  rcases u with ⟨p,i⟩
  rcases v with ⟨q,j⟩
  simp only [Nat.pair_eq_pair,address_eq]
  rintro ⟨rfl,h⟩
  rw [Fin.ext h]

theorem special_eq (a b : Switch.Test) :
    (enum Switch.Test).idxOf a = (enum Switch.Test).idxOf b ↔ a = b :=
  List.idxOf_inj (in_enum a) (in_enum b)

theorem rawIndex_inj : Function.Injective (rawIndex s) := by
  rintro (u|p) (v|q) <;>
    simp [rawIndex,pieceName,testName,atPos,Nat.pair_eq_pair,address_eq]
  exact fun hp hi => (piece_eq s _ _).mp (Nat.pair_eq_pair.mpr ⟨(address_eq s _ _).mpr hp,hi⟩)

theorem switchIndex_inj : Function.Injective (switchIndex s) := by
  rintro (u|p|a) (v|q|b) <;>
    simp [switchIndex,pieceName,testName,atPos,special,Nat.pair_eq_pair,address_eq,
      special_eq]
  exact fun hp hi => (piece_eq s _ _).mp (Nat.pair_eq_pair.mpr ⟨(address_eq s _ _).mpr hp,hi⟩)

def direct : Represents (rawProgram s) (Raw.circuit (matrix s)) where
  varId := token
  eqId := rawIndex s
  vars_inj := token_inj
  eqs_inj := rawIndex_inj s
  lines := by
    intro x
    rw [rawProgram,((piece_list s).append (tests_list s false)) x]
    apply exists_congr
    rintro (u|p) <;> rfl

def switched : Represents (switchProgram s) (Compile.circuit (matrix s)) where
  varId := token
  eqId := switchIndex s
  vars_inj := token_inj
  eqs_inj := switchIndex_inj s
  lines := by
    intro x
    rw [switchProgram,((piece_list s).append ((tests_list s true).append (extra_list s))) x]
    apply exists_congr
    rintro (u|p|t) <;> rfl

end RankUniversal.Graphs.Three
