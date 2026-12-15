import Arithmetic.Bases.Triangles.RotaTriangleTradeSite

/-!
# The local ten-cell trade

The rows U and V may coincide. A single-valued change function realizes
the table below without any assumption distinguishing those rows. The two
maps on slots specify which new cell witnesses each old projected pair.
-/
noncomputable section
namespace Rota.Triangle.Trade.Site
open Set
open scoped Classical

inductive Slot
  | rc | rb | uc | vb | qc | qb | qd | qe | ud | ve

open Slot

variable {G : Type*} [Group G] (w : Site G) (q : G)

def before : Slot → Tri G
  | rc => triple w.i w.r w.c w.a
  | rb => triple w.i w.r w.b w.s
  | uc => triple w.i w.u w.c w.s
  | vb => triple w.i w.v w.b w.a
  | qc => triple w.i q w.c (w.g q)
  | qb => triple w.i q w.b (w.h q)
  | qd => triple w.i q (w.d q) w.s
  | qe => triple w.i q (w.e q) w.a
  | ud => triple w.i w.u (w.d q) (w.g q)
  | ve => triple w.i w.v (w.e q) (w.h q)

def after : Slot → Tri G
  | rc => triple w.i w.r w.c w.s
  | rb => triple w.i w.r w.b w.a
  | uc => triple w.i w.u w.c (w.g q)
  | vb => triple w.i w.v w.b (w.h q)
  | qc => triple w.i q w.c w.a
  | qb => triple w.i q w.b w.s
  | qd => triple w.i q (w.d q) (w.g q)
  | qe => triple w.i q (w.e q) (w.h q)
  | ud => triple w.i w.u (w.d q) w.s
  | ve => triple w.i w.v (w.e q) w.a

def byCol : Slot → Slot
  | rc => qc
  | rb => qb
  | uc => rc
  | vb => rb
  | qc => uc
  | qb => vb
  | qd => ud
  | qe => ve
  | ud => qd
  | ve => qe

def byRow : Slot → Slot
  | rc => rb
  | rb => rc
  | uc => ud
  | vb => ve
  | qc => qd
  | qb => qe
  | qd => qb
  | qe => qc
  | ud => uc
  | ve => vb

lemma table_cover (l : Slot) (j : Fin 3) :
    ∃ m, w.after q m j = w.before q l j ∧ w.after q m (j+1) = w.before q l (j+1) := by
  rcases cases3 w.i j with rfl | rfl | rfl
  · refine ⟨l,?_⟩
    cases l <;> simp only [after,before,triple_fst,triple_snd,and_self]
  · refine ⟨byCol l,?_⟩
    cases l <;> simp only [byCol,after,before,inc_inc,triple_snd,triple_third,and_self]
  · refine ⟨byRow l,?_⟩
    cases l <;> simp only [byRow,after,before,dec_inc,triple_third,triple_fst,and_self]

omit [Group G] in
lemma rotate₂ (i : Fin 3) (x y z : G) : triple (i+2) z x y = triple i x y z := by
  rw [← inc_inc,rotate,rotate]

/-- Row and column determine the replacement symbol. -/
def symbol (x y : G) : G :=
  if x = q then
    if y = w.c then w.a else if y = w.b then w.s else if y = w.d q then w.g q else w.h q
  else if x = w.r then
    if y = w.c then w.s else w.a
  else if y = w.c then w.g q else if y = w.b then w.h q else if y = w.d q then w.s else w.a

def change (p : Tri G) : Tri G :=
  triple w.i (p w.i) (p (w.i+1)) (w.symbol q (p w.i) (p (w.i+1)))

namespace Good
variable {w q} (H : w.Good q)
include H

lemma table : w.support q = Set.range (w.before q) := by
  have hrb : ref (w.i+2) w.s w.r = w.before q rb := rotate₂ _ _ _ _
  have huc : ref (w.i+1) w.c w.s = w.before q uc := rotate _ _ _ _
  have hvb : ref (w.i+1) w.b w.a = w.before q vb := rotate _ _ _ _
  have hqd : w.helper q 2 = w.before q qd := rotate₂ _ _ _ _
  have hqe : w.helper q 3 = w.before q qe := rotate₂ _ _ _ _
  have hud : w.helper q 4 = w.before q Slot.ud := by
    change ref w.i w.u (w.d q) = _
    rw [ref,H.ud]
    rfl
  have hve : w.helper q 5 = w.before q Slot.ve := by
    change ref w.i w.v (w.e q) = _
    rw [ref,H.ve]
    rfl
  apply Set.Subset.antisymm
  · rintro p (hp | ⟨l,rfl⟩)
    · rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨rc,rfl⟩
      · exact ⟨uc,huc.symm⟩
      · exact ⟨rb,hrb.symm⟩
      exact ⟨vb,hvb.symm⟩
    fin_cases l
    · exact ⟨qc,rfl⟩
    · exact ⟨qb,rfl⟩
    · exact ⟨qd,hqd.symm⟩
    · exact ⟨qe,hqe.symm⟩
    · exact ⟨Slot.ud,hud.symm⟩
    exact ⟨Slot.ve,hve.symm⟩
  · rintro _ ⟨l,rfl⟩
    cases l
    · exact .inl (.inl rfl)
    · exact .inl (.inr (.inr (.inl hrb.symm)))
    · exact .inl (.inr (.inl huc.symm))
    · exact .inl (.inr (.inr (.inr hvb.symm)))
    · exact .inr ⟨0,rfl⟩
    · exact .inr ⟨1,rfl⟩
    · exact .inr ⟨2,hqd⟩
    · exact .inr ⟨3,hqe⟩
    · exact .inr ⟨4,hud⟩
    exact .inr ⟨5,hve⟩

lemma change_before (l : Slot) : w.change q (w.before q l) = w.after q l := by
  cases l <;> simp only [change,before,after,triple_fst,triple_snd,symbol,if_pos,if_false,
    H.qr.symm,H.qu.symm,H.qv.symm,H.ur,H.vr,H.bc,H.dc,H.db,H.ec,H.eb,H.de.symm]

lemma cover (j : Fin 3) (p : Tri G) (hp : p ∈ w.support q) :
    ∃ z ∈ w.support q, w.change q z j = p j ∧ w.change q z (j+1) = p (j+1) := by
  rw [H.table] at hp ⊢
  obtain ⟨l,rfl⟩ := hp
  obtain ⟨m,hm⟩ := w.table_cover q l j
  exact ⟨_,⟨m,rfl⟩,by rw [H.change_before]; exact hm⟩

lemma target_mem : w.target ∈ w.change q '' w.support q := by
  rw [H.table]
  exact ⟨_,⟨rc,rfl⟩,H.change_before rc⟩

end Good
end Rota.Triangle.Trade.Site
