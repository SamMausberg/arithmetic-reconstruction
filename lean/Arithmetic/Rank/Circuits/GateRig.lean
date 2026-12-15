import Arithmetic.Rank.Circuits.GateAxis

/-! Numbering the entire frame, including the isolated constructor values. -/
namespace RankUniversal.Graphs
open RankGap.Transfer RankGap.Graph922

theorem Lists.reindex {α β γ : Type*} {l : List α} {f : β → α} {g : γ → α}
    (h : Lists l f) (e : β ≃ γ) (k : ∀ i, f i = g (e i)) : Lists l g := by
  intro x
  rw [h]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,(k i).symm⟩
  · rintro ⟨j,rfl⟩
    exact ⟨e.symm j,(k _).trans (congrArg g (e.apply_symm_apply j))⟩

namespace Encoder

def anchor (i : Option ℕ) := Nat.pair 0 (Encodable.encode i)
def row (ij : Option ℕ × Option ℕ) := Nat.pair 1 (Encodable.encode ij)
def col (ij : Option ℕ × Option ℕ) := Nat.pair 2 (Encodable.encode ij)
def auxNode (ijb : ℕ × ℕ × ℕ) := Nat.pair 3 (Encodable.encode ijb)

def bodyId (b : Body) := (enum Body).idxOf b

theorem body_inj : Function.Injective bodyId :=
  fun b c => (List.idxOf_inj (in_enum b) (in_enum c)).mp

def aug (l : List ℕ) := none :: l.map some

def nodes (l : List ℕ) : List ℕ :=
  (aug l).map anchor ++ (((aug l) ×ˢ (aug l)).map row ++
    (((aug l) ×ˢ (aug l)).map col ++ (l ×ˢ (l ×ˢ (enum Body).map bodyId)).map auxNode))

variable {I : Type*} (f : I → ℕ)

def node : RigNode I → ℕ
  | .anchor i => anchor (i.map f)
  | .R i j => row (i.map f,j.map f)
  | .C i j => col (i.map f,j.map f)
  | .other i j b => auxNode (f i,f j,bodyId b)

theorem node_inj (inj : Function.Injective f) : Function.Injective (node f) := by
  intro x y
  cases x <;> cases y <;>
    simp [node,anchor,row,col,auxNode,Nat.pair_eq_pair,Encodable.encode_injective.eq_iff,
      (Option.map_injective inj).eq_iff,inj.eq_iff,body_inj.eq_iff]

theorem listsNodes {l : List ℕ} (h : Lists l f) : Lists (nodes l) (node f) := by
  have hb : Lists ((enum Body).map bodyId) bodyId := by
    intro x
    simp only [List.mem_map,in_enum,true_and]
  have a := h.option
  have hs := (a.map anchor).append (((a.product a).map row).append
    (((a.product a).map col).append ((h.product (h.product hb)).map auxNode)))
  apply hs.reindex (rigEquiv I)
  rintro (i|⟨i,j⟩|⟨i,j⟩|⟨i,j,b⟩) <;> rfl

def whereSlot (i j : ℕ) (s : Slot) := node id (rigSlot i j s)

theorem slot_eq (i j : I) (s : Slot) :
    whereSlot (f i) (f j) s = node f (rigSlot i j s) := by
  rcases s with a|b
  · fin_cases a <;> rfl
  · cases b <;> rfl

section
open Primrec

theorem anchor_prim : Primrec anchor :=
  Primrec₂.natPair.comp (const 0) Primrec.encode

theorem row_prim : Primrec row :=
  Primrec₂.natPair.comp (const 1) Primrec.encode

theorem col_prim : Primrec col :=
  Primrec₂.natPair.comp (const 2) Primrec.encode

theorem auxNode_prim : Primrec auxNode :=
  Primrec₂.natPair.comp (const 3) Primrec.encode

theorem aug_prim : Primrec aug :=
  list_cons.comp (const none) (PR.map .id option_some)

theorem nodes_prim : Primrec nodes :=
  list_append.comp (PR.map aug_prim anchor_prim)
    (list_append.comp (PR.map (PR.product aug_prim aug_prim) row_prim)
      (list_append.comp (PR.map (PR.product aug_prim aug_prim) col_prim)
        (PR.map (PR.product .id (PR.product .id (const _))) auxNode_prim)))

theorem whereSlot_prim (s : Slot) : Primrec₂ (fun i j => whereSlot i j s) := by
  apply Primrec₂.mk
  rcases s with a|b
  · fin_cases a
    · exact anchor_prim.comp (option_some.comp fst)
    · exact anchor_prim.comp (option_some.comp snd)
    · exact const (anchor none)
  · cases b
    · exact auxNode_prim.comp (pair fst (pair snd (const (bodyId .b1))))
    · exact auxNode_prim.comp (pair fst (pair snd (const (bodyId .b2))))
    · exact auxNode_prim.comp (pair fst (pair snd (const (bodyId .b3))))
    · exact col_prim.comp (pair (option_some.comp fst) (option_some.comp snd))
    · exact col_prim.comp (pair (option_some.comp fst) (const none))
    · exact col_prim.comp (pair (option_some.comp snd) (option_some.comp fst))
    · exact col_prim.comp (pair (option_some.comp snd) (const none))
    · exact col_prim.comp (pair (const none) (option_some.comp fst))
    · exact col_prim.comp (pair (const none) (option_some.comp snd))
    · exact row_prim.comp (pair (option_some.comp fst) (option_some.comp snd))
    · exact row_prim.comp (pair (option_some.comp fst) (const none))
    · exact row_prim.comp (pair (option_some.comp snd) (option_some.comp fst))
    · exact row_prim.comp (pair (option_some.comp snd) (const none))
    · exact row_prim.comp (pair (const none) (option_some.comp fst))
    · exact row_prim.comp (pair (const none) (option_some.comp snd))
    · exact auxNode_prim.comp (pair fst (pair snd (const (bodyId .t12))))
    · exact auxNode_prim.comp (pair fst (pair snd (const (bodyId .t13))))
    · exact auxNode_prim.comp (pair fst (pair snd (const (bodyId .t21))))
    · exact auxNode_prim.comp (pair fst (pair snd (const (bodyId .t23))))
    · exact auxNode_prim.comp (pair fst (pair snd (const (bodyId .t31))))
    · exact auxNode_prim.comp (pair fst (pair snd (const (bodyId .t32))))
    · exact auxNode_prim.comp (pair fst (pair snd (const (bodyId .u))))


end
end Encoder
end RankUniversal.Graphs
