import Arithmetic.Rank.Fields.RankPrimeEnumerable
import Arithmetic.Rank.Fields.RankPrimeReverse

/-!
Any fixed finite factorization certificate valid in characteristic zero
remains valid in all sufficiently large characteristics. This is proved
directly on the coefficient arithmetic and postfix evaluation.
-/
namespace RankUniversal.Calendar.Specialize
open Filter Coeff Postfix

theorem all {n : ℕ} {P : ℕ → ℕ → Prop} (h : ∀ i < n, ∀ᶠ m in atTop, P m i) :
    ∀ᶠ m in atTop, ∀ i < n, P m i := by
  induction n with
  | zero => simp
  | succ n ih =>
    filter_upwards [ih (fun i hi => h i (by omega)),h n (by omega)] with m hm hn
    exact Nat.forall_lt_succ_right.mpr ⟨hm,hn⟩

theorem iszero (x : Signed) : ∀ᶠ m in atTop, Coeff.iszero m x ↔ Coeff.iszero 0 x := by
  filter_upwards [eventually_gt_atTop x.1,eventually_gt_atTop x.2] with m h₁ h₂
  simp [Coeff.iszero,Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂]

theorem den (x : Scalar) : ∀ᶠ m in atTop, Coeff.den m x = Coeff.den 0 x := by
  filter_upwards [iszero x.2] with m h
  simp only [Coeff.den,h]

theorem add (x y : Scalar) : ∀ᶠ m in atTop, Coeff.add m x y = Coeff.add 0 x y := by
  filter_upwards [den x,den y] with m h₁ h₂
  rw [Coeff.add,Coeff.add,h₁,h₂]

theorem mul (x y : Scalar) : ∀ᶠ m in atTop, Coeff.mul m x y = Coeff.mul 0 x y := by
  filter_upwards [den x,den y] with m h₁ h₂
  rw [Coeff.mul,Coeff.mul,h₁,h₂]

theorem equal (x y : Scalar) : ∀ᶠ m in atTop, Coeff.equal m x y ↔ Coeff.equal 0 x y := by
  let z := plus (times x.1 (Coeff.den 0 y)) (neg (times y.1 (Coeff.den 0 x)))
  filter_upwards [den x,den y,iszero z] with m h₁ h₂ h
  rw [Coeff.equal,Coeff.equal,h₁,h₂]
  exact h

theorem seq {α : Type*} (n : ℕ) (f : ℕ → ℕ → α)
    (hf : ∀ i, ∀ᶠ m in atTop, f m i = f 0 i) :
    ∀ᶠ m in atTop, RankUniversal.seq n (f m) = RankUniversal.seq n (f 0) := by
  filter_upwards [all (n := n) (P := fun m i => f m i = f 0 i) (fun i _ => hf i)] with m h
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

theorem sum (n : ℕ) (f : ℕ → ℕ → Scalar)
    (hf : ∀ i, ∀ᶠ m in atTop, f m i = f 0 i) :
    ∀ᶠ m in atTop, Table.sum m n (f m) = Table.sum 0 n (f 0) := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ n ih =>
    filter_upwards [ih,hf n,add (Table.sum 0 n (f 0)) (f 0 n)] with m h₁ h₂ h
    change Coeff.add m (Table.sum m n (f m)) (f m n) = _
    rw [h₁,h₂]
    exact h

theorem plus (n : ℕ) (A B : Table) :
    ∀ᶠ m in atTop, Table.plus m n A B = Table.plus 0 n A B := by
  unfold Table.plus Table.tab
  exact seq _ _ (fun _ => seq _ _ (fun _ => add _ _))

theorem product (n r : ℕ) (A B : Table) :
    ∀ᶠ m in atTop, Table.product m n r A B = Table.product 0 n r A B := by
  unfold Table.product Table.tab
  exact seq _ _ (fun _ => seq _ _ (fun _ => sum _ _ (fun _ => mul _ _)))

theorem same {n : ℕ} {A B : Table} (h : Table.same 0 n A B) :
    ∀ᶠ m in atTop, Table.same m n A B := by
  unfold Table.same
  apply all
  intro i hi
  apply all
  intro j hj
  filter_upwards [equal (Table.entry A i j) (Table.entry B i j)] with m he
  exact he.mpr (h i hi j hj)

variable (n c : ℕ) (X : List Table)

theorem step (S : List Table) (t : Token) :
    ∀ᶠ m in atTop, (tableOps m n c X).step S t = (tableOps 0 n c X).step S t := by
  let A := (tableOps 0 n c X).top S.tail
  let B := (tableOps 0 n c X).top S
  filter_upwards [plus n A B,product n n A B] with m h₁ h₂
  unfold Ops.step
  split_ifs
  · rfl
  · rfl
  · rfl
  · exact congrArg (fun a => a :: S.tail.tail) h₁
  · exact congrArg (fun a => a :: S.tail.tail) h₂

theorem general_fold {α β : Type} (a : ℕ → α → β → α)
    (h : ∀ S t, ∀ᶠ m in atTop, a m S t = a 0 S t) (S : α) (w : List β) :
    ∀ᶠ m in atTop, w.foldl (a m) S = w.foldl (a 0) S := by
  induction w generalizing S with
  | nil => exact Eventually.of_forall fun _ => rfl
  | cons t w ih =>
    filter_upwards [h S t,ih (a 0 S t)] with m h₁ h₂
    rw [List.foldl_cons,List.foldl_cons,h₁,h₂]

theorem fold (S : List Table) (w : Word) :
    ∀ᶠ m in atTop, w.foldl (tableOps m n c X).step S = w.foldl (tableOps 0 n c X).step S :=
  general_fold (fun m => (tableOps m n c X).step) (step n c X) S w

theorem run (w : Word) :
    ∀ᶠ m in atTop, (tableOps m n c X).run w = (tableOps 0 n c X).run w := by
  filter_upwards [fold n c X [] w] with m h
  rw [Ops.run,Ops.run,h]
  rfl

theorem check {s : Instance} {u : Witness} {i j : ℕ} (h : Postfix.check 0 s u i j) :
    ∀ᶠ m in atTop, Postfix.check m s u i j := by
  filter_upwards [run u.1 s.1 u.2.2.1 (word s i j),
    product u.1 u.2.1 (u.2.2.2.1.getD i []) (u.2.2.2.2.getD j []),same h] with m h₁ h₂ h₃
  rw [Postfix.check,h₁,h₂]
  exact h₃

theorem valid {s : Instance} {u : Witness} (h : Valid 0 s u) :
    ∀ᶠ m in atTop, Valid m s u := by
  unfold Valid
  apply Eventually.and (Eventually.of_forall (fun _ => h.1))
  apply all
  intro i hi
  apply all
  intro j hj
  exact check (h.2 i hi j hj)

end RankUniversal.Calendar.Specialize
