import Arithmetic.Rank.Decidability.RankSigmaAbstract
import Arithmetic.Rank.Decidability.RankSigmaClosure

/-!
The register implementation of the candidate search. One full execution
of the predicate box counts as a single abstract step.
-/
namespace RankUniversal.Search
open Rule
noncomputable section

inductive Control where
  | candidate | bound | pulse
  deriving DecidableEq, Fintype

open Control
variable (b : Box (Fin 3))

abbrev State := Control ⊕ b.Reg
abbrev Input := Unit ⊕ State b

def c (v : Control) : Input b := Sum.inr (Sum.inl v)
def child (r : b.Reg) : Input b := Sum.inr (Sum.inr r)

def connect : Fin 3 ⊕ b.Reg → Input b
  | .inl i => if i = 0 then .inl () else if i = 1 then c b candidate else c b bound
  | .inr r => child b r

def switch (running failed succeeded : Rule (Input b)) : Rule (Input b) :=
  branch (child b b.done) running (branch (child b b.answer) failed succeeded)

def change : State b → Rule (Input b)
  | .inl .candidate => switch b (copy (c b candidate)) (copy (c b candidate)) (inc (c b candidate))
  | .inl .bound => switch b (copy (c b bound)) (inc (c b bound)) zero
  | .inl .pulse => switch b one one zero
  | .inr r => branch (child b b.done) (rename (connect b) zero (b.change r)) zero

def search : Box Unit where
  Reg := State b
  change := change b
  answer := Sum.inl pulse
  done := Sum.inl candidate

def state (z : ℕ × ℕ) (d : ℕ) (s : b.Reg → ℕ) : State b → ℕ
  | .inl .candidate => z.1
  | .inl .bound => z.2
  | .inl .pulse => d
  | .inr r => s r

variable (e : ℕ)
def run (j : ℕ) : State b → ℕ := (search b).trace (fun _ => e) j
def track (j : ℕ) := run b e j (.inl candidate)
def bit (j : ℕ) := run b e j (.inl pulse)

theorem track_step (j : ℕ) :
    track b e (j+1) = if bit b e (j+1) = 0 then track b e j+1 else track b e j := by
  let x := Sum.elim (fun _ : Unit => e) (run b e j)
  change val 0 x (change b (.inl candidate)) = if val 0 x (change b (.inl pulse)) = 0 then
    run b e j (.inl candidate) + 1 else run b e j (.inl candidate)
  simp only [change,switch,val,c,child,x,Sum.elim_inr]
  split_ifs <;> simp_all

theorem track_mono : Monotone (track b e) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [track_step]
  split <;> omega

theorem silent_iff_bounded :
    (search b).Silent e ↔ ∃ k, ∀ t, track b e t ≤ k := by
  constructor
  · rintro ⟨j,hj⟩
    refine ⟨track b e j,fun t => ?_⟩
    rcases Nat.le_total t j with ht|ht
    · exact track_mono b e ht
    · induction t,ht using Nat.le_induction with
      | base => exact le_rfl
      | succ t ht ih =>
        have he : bit b e (t+1) ≠ 0 := hj _ (by omega)
        rw [track_step,if_neg he]
        exact ih
  · intro h
    obtain ⟨j,hj⟩ := bounded_stable (track_mono b e) h
    refine ⟨j+1,?_⟩
    rintro (_|t) ht
    · omega
    · change bit b e (t+1) ≠ 0
      intro hzero
      have he := track_step b e t
      rw [if_pos hzero,hj (t+1) (by omega),hj t (by omega)] at he
      omega

theorem feed (z : ℕ × ℕ) (d : ℕ) (s : b.Reg → ℕ) :
    Sum.elim (fun _ : Unit => e) (state b z d s) ∘ connect b =
      Sum.elim (ask e z.1 z.2) s := by
  funext v
  cases v with
  | inr r => rfl
  | inl i =>
    by_cases h : i = 0
    · simp [connect,h,ask]
    · by_cases h' : i = 1 <;> simp [connect,h,h',ask,c,state]

theorem work (z : ℕ × ℕ) (d : ℕ) (s : b.Reg → ℕ) (hs : s b.done = 0) :
    (search b).step (fun _ => e) (state b z d s) =
      state b z 1 (b.step (ask e z.1 z.2) s) := by
  funext v
  change val 0 (Sum.elim (fun _ : Unit => e) (state b z d s)) (change b v) = _
  rcases v with r|r
  · cases r <;> simp [change,switch,val,c,child,state,hs]
  · simp only [change,val,child,Sum.elim_inr,state,hs,if_true,rename_val]
    rw [feed]
    rfl

theorem reset (z : ℕ × ℕ) (d : ℕ) (s : b.Reg → ℕ) (hs : s b.done ≠ 0) :
    (search b).step (fun _ => e) (state b z d s) =
      if s b.answer = 0 then state b (z.1,z.2+1) 1 0 else state b (z.1+1,0) 0 0 := by
  split
  next ha =>
    funext v
    change val 0 (Sum.elim (fun _ : Unit => e) (state b z d s)) (change b v) = _
    rcases v with (_|_|_)|r <;> simp [change,switch,val,c,child,state,hs,ha]
  next ha =>
    funext v
    change val 0 (Sum.elim (fun _ : Unit => e) (state b z d s)) (change b v) = _
    rcases v with (_|_|_)|r <;> simp [change,switch,val,c,child,state,hs,ha]

variable {b e} {g : Predicate}

theorem one_round (hb : b.Computes g) {j d : ℕ} {z : ℕ × ℕ}
    (h : run b e j = state b z d 0) :
    ∃ u > j, ∃ v, run b e u = state b (advance g e z) v 0 := by
  let y := ask e z.1 z.2
  obtain ⟨m,hm,hm'⟩ := hb y
  have hs (t : ℕ) (ht : t ≤ m) :
      ∃ v, run b e (j+t) = state b z v (b.trace y t) := by
    induction t with
    | zero => exact ⟨d,h⟩
    | succ t ih =>
      obtain ⟨v,hv⟩ := ih (by omega)
      refine ⟨1,?_⟩
      rw [← Nat.add_assoc]
      change (search b).step (fun _ => e) (run b e (j+t)) = _
      rw [hv,work b e z v _ (hm _ ht)]
      rfl
  obtain ⟨v,hv⟩ := hs m le_rfl
  obtain ⟨hd,ha⟩ := hm' m le_rfl
  refine ⟨j+m+1,by omega,?_⟩
  change ∃ u, (search b).step (fun _ => e) (run b e (j+m)) = state b (advance g e z) u 0
  rw [hv,reset b e z v _ hd,ha,advance]
  unfold y
  split
  · exact ⟨1,rfl⟩
  · exact ⟨0,rfl⟩

theorem boundary (hb : b.Computes g) (e r : ℕ) :
    ∃ j ≥ r, ∃ d, run b e j = state b (pair g e r) d 0 := by
  induction r with
  | zero =>
    refine ⟨0,le_rfl,0,?_⟩
    funext v
    rcases v with (_|_|_)|r <;> rfl
  | succ r ih =>
    obtain ⟨j,hj,d,h⟩ := ih
    obtain ⟨u,hu,v,hv⟩ := one_round hb h
    exact ⟨u,by omega,v,hv⟩

theorem correct (hb : b.Computes g) (e : ℕ) :
    (search b).Silent e ↔ Hole g e := by
  rw [silent_iff_bounded,← bounded_iff]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,fun r => ?_⟩
    obtain ⟨j,_,d,hj⟩ := boundary hb e r
    have h := hk j
    unfold track at h
    rw [hj] at h
    exact h
  · rintro ⟨k,hk⟩
    refine ⟨k,fun t => ?_⟩
    obtain ⟨j,hj,d,h⟩ := boundary hb e t
    apply (track_mono b e hj).trans
    unfold track
    rw [h]
    exact hk t

theorem program (g : Predicate) (hg : Primrec g) :
    ∃ b : Box Unit, ∀ e, b.Silent e ↔ Hole g e := by
  obtain ⟨b,hb⟩ := Box.realizes_primrec hg
  exact ⟨search b,correct hb⟩

end
end RankUniversal.Search
