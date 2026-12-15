import Arithmetic.Bases.Prefix.DeltaCycle
import Arithmetic.Bases.Arrays.RotaDownshift

/-! Filling open positions by the palette downshift theorem. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {h m : ℕ}

/-- Edge index in a position of a candidate column. -/
def offset (c : ZMod m) (s : ℕ) := c + ((2*s : ℕ) : ZMod m)

lemma offset_right {c d : ZMod m} {s : ℕ} (he : offset c s = offset d s) : c = d :=
  add_right_cancel he

/-- A cyclic schedule. The layers are numbered from zero through h.
    Column i omits layer i.1. -/
structure Schedule (h m : ℕ) where
  centre : Early h → ZMod m
  distinct : Injective centre
  layer : Early h → Fin h → Fin (h+1)
  above : ∀ i s, i.1.val ≤ s.val → layer i s = s.succ
  across : ∀ i, Injective (layer i)
  hit : ∀ i p, p.val ≠ i.1.val → ∃ s, layer i s = p
  miss : ∀ i s, (layer i s).val ≠ i.1.val
  separate : ∀ i j s t, layer i s = layer j t →
    offset (centre i) s.val = offset (centre j) t.val → i = j ∧ s = t

/-- Each open slot will receive one layer of smaller index. -/
abbrev Hole (h : ℕ) := {a : Early h × Fin h // a.2.val < a.1.1.val}

namespace Hole

def col (a : Hole h) : Early h := a.1.1
def pos (a : Hole h) : Fin h := a.1.2
def edge (c : Early h → ZMod m) (a : Hole h) := offset (c a.col) a.pos.val
def old (a : Hole h) := a.pos.val + 1

lemma old_left (i : Early h) :
    BijOn old {a : Hole h | a.col = i} (Icc 1 i.1.val) := by
  refine ⟨?_,?_,?_⟩
  · intro a ha
    change a.col = i at ha
    change 1 ≤ a.pos.val+1 ∧ a.pos.val+1 ≤ i.1.val
    have hl : a.pos.val < a.col.1.val := a.property
    rw [ha] at hl
    omega
  · intro a ha b hb he
    apply Subtype.ext
    exact Prod.ext ((show a.col = i from ha).trans (show b.col = i from hb).symm)
      (Fin.ext (Nat.add_right_cancel he))
  · intro n hn
    obtain ⟨hn',hn''⟩ := hn
    have he : n-1 < i.1.val := by omega
    let p : Fin h := ⟨n-1,he.trans i.1.isLt⟩
    exact ⟨⟨(i,p),he⟩,rfl,show n-1+1=n by omega⟩

lemma old_right {c : Early h → ZMod m} (hc : Injective c) (b : ZMod m) :
    InjOn old {a : Hole h | edge c a = b} := by
  intro a ha a' ha' he
  have hp : a.pos = a'.pos := Fin.ext (Nat.add_right_cancel he)
  have hh : edge c a = edge c a' :=
    (show edge c a = b from ha).trans (show edge c a' = b from ha').symm
  unfold edge at hh
  rw [hp] at hh
  exact Subtype.ext (Prod.ext (hc (offset_right hh)) hp)

end Hole

namespace Schedule
variable {c : Early h → ZMod m}

/-- Existence of a schedule for any distinct chosen centres.
    Upper positions are fixed in advance independently of the downshift. -/
theorem exists_schedule (hc : Injective c) : ∃ S : Schedule h m, S.centre = c := by
  obtain ⟨f,hl,hr,ho⟩ := Rota.downshift Hole.col (Hole.edge c) Hole.old
    (fun i : Early h ↦ i.1.val) Hole.old_left (Hole.old_right hc)
  have lt_old : ∀ a : Hole h, f a < a.col.1.val :=
    fun a ↦ ((hl a.col).mapsTo (show a ∈ {b | Hole.col b = a.col} from rfl)).2
  let layer : Early h → Fin h → Fin (h+1) := fun i s ↦
    if hsi : s.val < i.1.val then
      let a : Hole h := ⟨(i,s),hsi⟩
      ⟨f a, (lt_old a).trans (Nat.lt_succ_of_lt i.1.isLt)⟩
    else s.succ
  have low : ∀ i s, ∀ hsi : s.val < i.1.val,
      (layer i s).val = f ⟨(i,s),hsi⟩ := by
    intro i s hsi
    simp only [layer, dif_pos hsi]
  have small : ∀ i s, s.val < i.1.val → (layer i s).val < i.1.val := by
    intro i s hsi
    rw [low i s hsi]
    exact lt_old _
  have high : ∀ i s, i.1.val ≤ s.val → layer i s = s.succ := by
    intro i s hsi
    simp only [layer, dif_neg (Nat.not_lt.mpr hsi)]
  have near : ∀ i j s t, s.val < i.1.val → j.1.val ≤ t.val →
      layer i s = layer j t → offset (c i) s.val = offset (c j) t.val → False := by
    intro i j s t hsi htj he he'
    have hh := congrArg Fin.val he
    rw [low i s hsi,high j t htj,Fin.val_succ] at hh
    rcases ho ⟨(i,s),hsi⟩ with hz | ⟨a,ha,ha'⟩
    · rw [hz] at hh
      omega
    have hs : a.pos.val = t.val := Nat.add_right_cancel (ha'.trans hh)
    change offset (c a.col) a.pos.val = offset (c i) s.val at ha
    rw [hs,he'] at ha
    have hec := hc (offset_right ha)
    have hx : a.pos.val < a.col.1.val := a.property
    rw [hec,hs] at hx
    omega
  refine ⟨⟨c,hc,layer,high,?_,?_,?_,?_⟩,rfl⟩
  · intro i s t he
    have hh := congrArg Fin.val he
    rcases lt_or_ge s.val i.1.val with hsi | hsi <;>
      rcases lt_or_ge t.val i.1.val with hti | hti
    · rw [low i s hsi,low i t hti] at hh
      have he' := (hl i).injOn
        (show (⟨(i,s),hsi⟩ : Hole h) ∈ {a | Hole.col a = i} from rfl)
        (show (⟨(i,t),hti⟩ : Hole h) ∈ {a | Hole.col a = i} from rfl) hh
      exact congrArg Hole.pos he'
    · have h := small i s hsi
      rw [he,high i t hti,Fin.val_succ] at h
      omega
    · have h := small i t hti
      rw [← he,high i s hsi,Fin.val_succ] at h
      omega
    · rw [high i s hsi,high i t hti,Fin.val_succ,Fin.val_succ] at hh
      exact Fin.ext (Nat.add_right_cancel hh)
  · intro i p hp
    rcases lt_or_gt_of_ne hp with hpi | hpi
    · obtain ⟨a,ha,ha'⟩ := (hl i).surjOn (show p.val ∈ Ico 0 i.1.val from ⟨Nat.zero_le _,hpi⟩)
      obtain ⟨⟨j,s⟩,hs⟩ := a
      change j = i at ha
      subst j
      exact ⟨s,Fin.ext ((low i s hs).trans ha')⟩
    · let s : Fin h := ⟨p.val-1,by omega⟩
      have hs : i.1.val ≤ s.val := by change i.1.val ≤ p.val-1; omega
      refine ⟨s,?_⟩
      rw [high i s hs]
      exact Fin.ext (show p.val-1+1 = p.val by omega)
  · intro i s
    rcases lt_or_ge s.val i.1.val with hsi | hsi
    · exact (small i s hsi).ne
    · rw [high i s hsi,Fin.val_succ]
      omega
  · intro i j s t he he'
    rcases lt_or_ge s.val i.1.val with hsi | hsi <;>
      rcases lt_or_ge t.val j.1.val with htj | htj
    · have hh := congrArg Fin.val he
      rw [low i s hsi,low j t htj] at hh
      have ha := hr (offset (c i) s.val)
        (show (⟨(i,s),hsi⟩ : Hole h) ∈ {a | Hole.edge c a = offset (c i) s.val} from rfl)
        (show (⟨(j,t),htj⟩ : Hole h) ∈ {a | Hole.edge c a = offset (c i) s.val} from he'.symm) hh
      exact ⟨congrArg Hole.col ha,congrArg Hole.pos ha⟩
    · exact (near i j s t hsi htj he he').elim
    · exact (near j i t s htj hsi he.symm he'.symm).elim
    · have hh := congrArg Fin.val he
      rw [high i s hsi,high j t htj,Fin.val_succ,Fin.val_succ] at hh
      have hst : s = t := Fin.ext (Nat.add_right_cancel hh)
      rw [hst] at he'
      exact ⟨hc (offset_right he'),hst⟩

end Schedule
end Rota.Delta
