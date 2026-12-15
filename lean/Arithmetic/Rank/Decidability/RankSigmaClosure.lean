import Arithmetic.Rank.Decidability.RankSigmaSparse
import Arithmetic.Rank.Decidability.RankSigmaPrimitive

/-!
Load a natural number into a read-only input of a box with a unary chain.
All rules involving the input number are copies of a fixed rule or
copies of a preceding cell. This keeps the syntax effectively uniform.
-/
namespace RankUniversal.Box
open Rule
noncomputable section

variable (b : Box Unit) (e : ℕ)

def Silent : Prop := ∃ k, ∀ j ≥ k, b.trace (fun _ => e) j b.answer ≠ 0

abbrev RegWithInput := Fin (e+1) ⊕ Option b.Reg

def last : RegWithInput b e := Sum.inl (Fin.last e)
def parameter : RegWithInput b e := Sum.inr none
def cell (r : b.Reg) : RegWithInput b e := Sum.inr (some r)

def wire : Unit ⊕ b.Reg → RegWithInput b e :=
  Sum.elim (fun _ => parameter b e) (cell b e)

def load : RegWithInput b e → Rule (RegWithInput b e)
  | .inl r => if r.val = 0 then .one else .copy (.inl ⟨r.val-1,by omega⟩)
  | .inr none => .branch (last b e) .time (.copy (parameter b e))
  | .inr (some r) => .branch (last b e) .zero (rename (wire b e) .zero (b.change r))

def closed : Machine (RegWithInput b e) :=
  ⟨b.load e,cell b e b.answer,cell b e b.answer⟩

theorem chain (j : ℕ) (r : Fin (e+1)) :
    (b.closed e).run j (.inl r) = if r.val < j then 1 else 0 := by
  induction j generalizing r with
  | zero => simp [Machine.run]
  | succ j ih =>
    change val j ((b.closed e).run j) (b.load e (.inl r)) = _
    rw [load]
    split
    next h => rw [h,if_pos (Nat.succ_pos j)]; rfl
    next h =>
      rw [val,ih]
      simp only
      split_ifs <;> omega

theorem chain_ready (j : ℕ) : (b.closed e).run j (last b e) = if e < j then 1 else 0 :=
  b.chain e j (Fin.last e)

theorem parameter_set (j : ℕ) :
    (b.closed e).run (e+1+j) (parameter b e) = e := by
  induction j with
  | zero =>
    change val e ((b.closed e).run e)
      (.branch (last b e) .time (.copy (parameter b e))) = e
    rw [val,b.chain_ready,if_neg (Nat.lt_irrefl e),if_pos rfl,val]
  | succ j ih =>
    rw [←Nat.add_assoc]
    change val (e+1+j) ((b.closed e).run (e+1+j))
      (.branch (last b e) .time (.copy (parameter b e))) = e
    rw [val,b.chain_ready,if_pos (show e < e+1+j by omega),if_neg (by decide : (1:ℕ) ≠ 0),val,ih]

theorem closed_trace (j : ℕ) :
    (b.closed e).run (e+1+j) ∘ cell b e = b.trace (fun _ => e) j := by
  induction j with
  | zero =>
    funext r
    change val e ((b.closed e).run e) (b.load e (.inr (some r))) = 0
    rw [load,val,b.chain_ready,if_neg (Nat.lt_irrefl e),if_pos rfl,val]
  | succ j ih =>
    funext r
    rw [←Nat.add_assoc]
    change val (e+1+j) ((b.closed e).run (e+1+j)) (b.load e (.inr (some r))) = _
    have hw : (b.closed e).run (e+1+j) ∘ wire b e =
        Sum.elim (fun _ => e) (b.trace (fun _ => e) j) := by
      funext u
      cases u with
      | inl a => exact b.parameter_set e j
      | inr v => exact congrFun ih v
    rw [load,val,b.chain_ready,if_pos (show e < e+1+j by omega),if_neg (by decide : (1:ℕ) ≠ 0),rename_val,hw]
    rfl

theorem emission (j : ℕ) :
    (b.closed e).emit (e+1+j) = 0 ↔ b.trace (fun _ => e) j b.answer ≠ 0 := by
  have he := congrFun (b.closed_trace e j) b.answer
  change (b.closed e).run (e+1+j) (cell b e b.answer) = _ at he
  change (if (b.closed e).run (e+1+j) (cell b e b.answer) = 0 ∧
      (b.closed e).run (e+1+j) (cell b e b.answer) = 0 then 1 else 0) = 0 ↔ _
  simp [he]

theorem closed_quiet : (b.closed e).Quiet ↔ b.Silent e := by
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k,fun j hj => (b.emission e j).mp (hk _ (by omega))⟩
  · rintro ⟨k,hk⟩
    refine ⟨e+1+k,fun j hj => ?_⟩
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show e+1 ≤ j by omega)
    exact (b.emission e l).mpr (hk _ (by omega))

def problem := Polynomial.objective (b.closed e).slow

theorem attainment (K : Type*) [Field K] :
    (∃ w, IsLeast (NCPoly.costs K (b.problem e)) w) ↔ b.Silent e :=
  ((b.closed e).slowed_attainment K).trans (b.closed_quiet e)

end
end RankUniversal.Box
