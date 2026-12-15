import Arithmetic.Rank.Fields.RankIneqPoly

/-! Total postfix words are first reprinted canonically, including
malformed words. This makes every concatenation into an honest term. -/
namespace RankIneq
open RankUniversal RankUniversal.Postfix NCPoly Primrec

def wordOps (c : ℕ) : Ops Word where
  var i := [(0,min i c)]
  lit i := [(1,i)]
  neg p := p ++ [(2,0)]
  add p q := p ++ q ++ [(3,0)]
  mul p q := p ++ q ++ [(4,0)]

def name {c m n : ℕ} : Var (Fin (c+1)) n m → ℕ
  | .inl i => i.val
  | .inr (k,j) => c+1+Nat.pair k j

def topIndex (c m n : ℕ) := c+1+Nat.pair n m

theorem names (c m n : ℕ) :
    Function.Injective (fun x : Var (Fin (c+1)) n m => index (topIndex c m n) (name x)) := by
  have hm (x : Var (Fin (c+1)) n m) : name x ≤ topIndex c m n := by
    rcases x with i|⟨k,j⟩
    · simp only [name,topIndex]
      omega
    · exact Nat.add_le_add_left ((Nat.pair_lt_pair_left _ k.isLt).trans
        (Nat.pair_lt_pair_right _ j.isLt)).le _
  intro x y h
  have he := congrArg Fin.val h
  simp only [index,min_eq_left (hm _)] at he
  rcases x with i|⟨k,j⟩ <;> rcases y with i'|⟨k',j'⟩ <;>
    simp [name,Nat.pair_eq_pair,Fin.val_inj] at he ⊢ <;> first | tauto | omega

theorem printed (c m n : ℕ) (w : Word) :
    serialize (name (n := n) (m := m)) (lift ((syntaxOps c).run w)) = (wordOps c).run w := by
  have h : (syntaxOps c).Hom (wordOps c)
      (fun p => serialize (name (n := n) (m := m)) (lift p)) :=
    ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  exact h.run_map w

variable {α : Type*} [Primcodable α] {c : α → ℕ} {S : α → List Word} {t : α → Token}

theorem top_prim (_hc : Primrec c) (hs : Primrec S) :
    Primrec fun a => (wordOps (c a)).top (S a) := by
  exact (list_getD [(1,0)]).comp hs (const 0)

set_option maxHeartbeats 600000 in
theorem step_prim (hc : Primrec c) (hs : Primrec S) (ht : Primrec t) :
    Primrec fun a => (wordOps (c a)).step (S a) (t a) := by
  have hv := Graphs.PR.singleton ((const 0).pair (nat_min.comp (snd.comp ht) hc))
  have hn := Graphs.PR.singleton ((const 1).pair (snd.comp ht))
  have hu := top_prim hc hs
  have hu' := top_prim hc (list_tail.comp hs)
  have hneg := list_append.comp hu (const [(2,0)])
  have hadd := list_append.comp (list_append.comp hu' hu) (const [(3,0)])
  have hmul := list_append.comp (list_append.comp hu' hu) (const [(4,0)])
  have he (i : ℕ) := Primrec.eq.comp (fst.comp ht) (const i)
  have htail := list_tail.comp hs
  have htail' := list_tail.comp htail
  exact Primrec.ite (he 0) (list_cons.comp hv hs)
    (Primrec.ite (he 1) (list_cons.comp hn hs)
      (Primrec.ite (he 2) (list_cons.comp hneg htail)
        (Primrec.ite (he 3) (list_cons.comp hadd htail') (list_cons.comp hmul htail'))))

theorem normal_prim {w : α → Word} (hc : Primrec c) (hw : Primrec w) :
    Primrec fun a => (wordOps (c a)).run (w a) := by
  have h : Primrec₂ (fun a (z : List Word × Token) =>
      (wordOps (c a)).step z.1 z.2) :=
    Primrec₂.mk (step_prim (hc.comp fst) (fst.comp snd) (snd.comp snd))
  exact top_prim hc (list_foldl hw (const []) h)

end RankIneq
