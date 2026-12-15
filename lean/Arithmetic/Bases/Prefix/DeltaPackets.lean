import Arithmetic.Bases.Prefix.DeltaTerminal

/-! Arrange each rank-two layer of the ordinary bases into edge pairs. -/
noncomputable section
open Set Function
namespace Rota.Delta
variable {α : Type*} {h m δ : ℕ} {R : Rank α} {F : ℕ → Set α} {X : Set α}

/-- Every prescribed prefix of the flag is spanned by the row within it. -/
def Adapted (R : Rank α) (F : ℕ → Set α) (h : ℕ) (X : Set α) : Prop :=
  R.Base X ∧ ∀ j ≤ h+1, (X ∩ F j).ncard = 2*j

/-- The two labels from level p of an adapted row. -/
def piece (F : ℕ → Set α) (X : Set α) (p : Fin (h+1)) :=
  (X ∩ F (p.val+1)) \ (X ∩ F p.val)

namespace Frame

variable [Finite α] (fr : Frame R F h δ)
include fr

lemma piece_card (hx : Adapted R F h X) (p : Fin (h+1)) :
    (piece F X p).ncard = 2 := by
  have hs : X ∩ F p.val ⊆ X ∩ F (p.val+1) :=
    inter_subset_inter_right X (fr.step (Nat.le_succ _))
  have hh := ncard_diff_add_ncard_of_subset hs
  rw [hx.2 p.val (by omega),hx.2 _ (by omega)] at hh
  unfold piece
  omega

lemma piece_rank (hx : Adapted R F h X) (p : Fin (h+1)) :
    R.over (F p.val) (piece F X p) = 2 := by
  have hs : X ∩ F (p.val+1) ⊆ F p.val ∪ piece F X p := by
    rintro x ⟨hx,hy⟩
    by_cases h : x ∈ F p.val
    · exact Or.inl h
    · exact Or.inr ⟨⟨hx,hy⟩,fun he ↦ h he.2⟩
  have hi := R.subrank hx.1.2 (show X ∩ F (p.val+1) ⊆ X from inter_subset_left)
  rw [hx.2 _ (by omega)] at hi
  have hm := R.mono hs
  have ha := R.over_add (F p.val) (piece F X p)
  have hc := (R.over (F p.val)).cap (piece F X p)
  rw [fr.piece_card hx] at hc
  rw [fr.rank _ (by omega)] at ha
  omega

lemma last_card (hx : Adapted R F h X) : (X \ F (h+1)).ncard = δ := by
  have h := ncard_inter_add_ncard_diff_eq_ncard X (F (h+1))
  rw [hx.2 _ le_rfl,R.base_ncard hx.1,fr.total] at h
  omega

lemma last_live (hx : Adapted R F h X) {x : α} (hm : x ∈ X \ F (h+1)) :
    R.over (F (h+1)) {x} = 1 := by
  let A := X ∩ F (h+1)
  have he : x ∉ A := fun h ↦ hm.2 h.2
  have hs : insert x A ⊆ X := insert_subset_iff.mpr ⟨hm.1,inter_subset_left⟩
  have hi := R.subrank hx.1.2 hs
  rw [ncard_insert_of_notMem he,show A.ncard = 2*(h+1) from hx.2 _ le_rfl] at hi
  have hh := R.mono (show insert x A ⊆ insert x (F (h+1)) from
    insert_subset_insert inter_subset_right)
  have ha := R.over_insert (F (h+1)) x
  rw [fr.rank _ le_rfl] at ha
  have ht := (R.over (F (h+1))).singleton x
  omega

end Frame

variable {O : ZMod m → Set α}

/-- The two labels of a row at each layer are oriented left and right.
    Edge e uses the left label of e and the right label of e+1. -/
structure Packets (R : Rank α) (F : ℕ → Set α) (h δ : ℕ) (O : ZMod m → Set α) where
  frame : Frame R F h δ
  rows : ∀ i, Adapted R F h (O i)
  left : Fin (h+1) → ZMod m → α
  right : Fin (h+1) → ZMod m → α
  top : Fin δ → ZMod m → α
  order : ∀ p i, piece F (O i) p = {left p i,right p i}
  localPair : ∀ p i, R.over (F p.val) {left p i,right p i} = 2
  edgePair : ∀ p i, R.over (F p.val) {left p i,right p (i+1)} = 2
  extra : ∀ a r, top a r ∈ O r \ F (h+1)

namespace Packets

theorem exists_packets [Finite α] [NeZero m] (fr : Frame R F h δ)
    (rows : ∀ i, Adapted R F h (O i)) : Nonempty (Packets R F h δ O) := by
  have hp (p : Fin (h+1)) := (R.over (F p.val)).orient_cycle
    (A := fun i ↦ piece F (O i) p) (fun i ↦ fr.piece_card (rows i) p)
    (fun i ↦ fr.piece_rank (rows i) p)
  choose L D horder hlocal hedge using hp
  have top : ∀ _ : Fin δ, ∀ r, ∃ x, x ∈ O r \ F (h+1) := by
    intro a r
    exact (ncard_pos).mp (by rw [fr.last_card (rows r)]; exact Nat.zero_lt_of_lt a.isLt)
  choose t ht using top
  exact ⟨⟨fr,rows,L,D,t,horder,hlocal,hedge,ht⟩⟩

variable (P : Packets R F h δ O)

/-- Evaluation of an individual token in its assigned row. -/
def label : Token h m δ → α
  | .inl (p,e,false) => P.left p e
  | .inl (p,e,true) => P.right p (e+1)
  | .inr (a,r) => P.top a r

/-- Both labels assigned to an indexed edge of a layer. -/
def onEdge (p : Fin (h+1)) (e : ZMod m) : Set α := {P.left p e,P.right p (e+1)}

lemma edge_rank (p : Fin (h+1)) (e : ZMod m) :
    R.over (F p.val) (P.onEdge p e) = 2 := P.edgePair p e

lemma edge_card (p : Fin (h+1)) (e : ZMod m) : (P.onEdge p e).ncard = 2 :=
  ncard_pair ((R.over (F p.val)).ind_pair_ne (P.edgePair p e))

lemma label_piece (p : Fin (h+1)) (e : ZMod m) (b : Bool) :
    P.label (.inl (p,e,b)) ∈ piece F (O (tokenRow (δ := δ) (.inl (p,e,b)))) p := by
  cases b <;> rw [P.order] <;> simp [label]

lemma label_row (a : Token h m δ) : P.label a ∈ O (tokenRow a) := by
  rcases a with ⟨p,e,b⟩ | ⟨a,r⟩
  · exact (P.label_piece p e b).1.1
  · exact (P.extra a r).1

lemma label_between (p : Fin (h+1)) (e : ZMod m) (b : Bool) :
    P.label (.inl (p,e,b)) ∈ F (p.val+1) \ F p.val := by
  have hl := P.label_piece p e b
  exact ⟨hl.1.2,fun h ↦ hl.2 ⟨hl.1.1,h⟩⟩

lemma edge_subset (p : Fin (h+1)) (e : ZMod m) : P.onEdge p e ⊆ F (p.val+1) :=
  pair_subset_iff.mpr ⟨(P.label_between p e false).1,(P.label_between p e true).1⟩

lemma layer_unique {p q : Fin (h+1)} {e d : ZMod m} {b c : Bool}
    (he : P.label (.inl (p,e,b)) = P.label (.inl (q,d,c))) : p = q := by
  have hp := P.label_between p e b
  have hq := P.label_between q d c
  rw [he] at hp
  rcases lt_trichotomy p.val q.val with h | h | h
  · exact (hq.2 (P.frame.step (show p.val+1 ≤ q.val from h) hp.1)).elim
  · exact Fin.ext h
  · exact (hp.2 (P.frame.step (show q.val+1 ≤ p.val from h) hq.1)).elim

lemma below_extra (p : Fin (h+1)) (e : ZMod m) (b : Bool) (a : Fin δ) (r : ZMod m) :
    P.label (.inl (p,e,b)) ≠ P.label (.inr (a,r)) := by
  intro he
  have hl := P.frame.step (show p.val+1 ≤ h+1 from p.isLt) (P.label_between p e b).1
  rw [he] at hl
  exact (P.extra a r).2 hl

lemma local_ne (p : Fin (h+1)) (e : ZMod m) : P.left p e ≠ P.right p e :=
  (R.over (F p.val)).ind_pair_ne (P.localPair p e)

/-- Tokens in a given row have distinct labels, even when labels of different
    rows coincide as elements of the original matroid. -/
lemma label_inj {a b : Token h m δ} (hr : tokenRow a = tokenRow b) (he : P.label a = P.label b) :
    a = b := by
  rcases a with ⟨p,e,u⟩ | ⟨j,r⟩ <;> rcases b with ⟨q,d,v⟩ | ⟨k,s⟩
  · obtain rfl := P.layer_unique he
    cases u <;> cases v <;> simp only [row_left,row_right,label] at hr he
    · rw [hr]
    · rw [hr] at he
      exact (P.local_ne _ _ he).elim
    · rw [← hr] at he
      exact (P.local_ne _ _ he.symm).elim
    · rw [add_right_cancel hr]
  · exact (P.below_extra _ _ _ _ _ he).elim
  · exact (P.below_extra _ _ _ _ _ he.symm).elim
  · change r = s at hr
    rw [hr,fin_small_eq P.frame.delta j k]

end Packets
end Rota.Delta
