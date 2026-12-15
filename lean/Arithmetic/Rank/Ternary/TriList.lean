import Arithmetic.Rank.Ternary.Tri94

/-!
# Certified literal list of the forbidden pairs

These are the computable lists exported by TriDump. The proof applies
to every enumerated circuit and, in particular, to the 94-vertex graph.
-/

namespace RankGap.Ternary.Export

open Graph922

variable {Γ E : Type}

instance : Enumerated Switch.Var where
  all := [.A,.C,.T,.S,.B,.D,.U,.J,.W,.X,.H]
  mem := by intro i; cases i <;> decide

instance : Enumerated Switch.Test where
  all := [.square,.left,.right,.invert,.comm1,.comm2,.ca,.ac,.subtract,.out]
  mem := by intro i; cases i <;> decide

instance [Enumerated Γ] : Enumerated (Atom Γ) where
  all := .zero :: .one :: (enum Γ).map .var
  mem := by intro i; cases i <;> simp

instance [Enumerated Γ] [Enumerated E] : Enumerated (Node Γ E) where
  all := (enum Slot).map .fixed ++ (enum _).map .master ++
    (enum _).map .reader1 ++ (enum _).map .reader2 ++ (enum _).map .primary ++
    (enum _).map .calibrate ++ (enum _).map .column
  mem := by intro i; cases i <;> simp

inductive Rule (Γ E : Type)
  | frame (p : Slot × Slot)
  | equal12 (x : Atom Γ)
  | equal21 (x : Atom Γ)
  | pinZero
  | pinOne
  | blank1 (x : Atom Γ)
  | blank2 (x : Atom Γ)
  | free1 (x : Atom Γ)
  | free2 (x : Atom Γ)
  | read1 (x : Atom Γ)
  | read2 (x : Atom Γ)
  | main1 (i : E)
  | main2 (i : E)
  | cal1 (i : E)
  | cal2 (i : E)
  | plus (i : E)
  | timesBlank (i : E)
  | timesFree (i : E)
  | calibrate (i : E)
  | check (i : E)

instance [Enumerated Γ] [Enumerated E] : Enumerated (Rule Γ E) where
  all := (enum _).map .frame ++ (enum _).map .equal12 ++ (enum _).map .equal21 ++
    [.pinZero,.pinOne] ++ (enum _).map .blank1 ++ (enum _).map .blank2 ++
    (enum _).map .free1 ++ (enum _).map .free2 ++ (enum _).map .read1 ++
    (enum _).map .read2 ++ (enum _).map .main1 ++ (enum _).map .main2 ++
    (enum _).map .cal1 ++ (enum _).map .cal2 ++ (enum _).map .plus ++
    (enum _).map .timesBlank ++ (enum _).map .timesFree ++
    (enum _).map .calibrate ++ (enum _).map .check
  mem := by intro i; cases i <;> simp

variable (D : Circuit Γ E)

def Rule.active : Rule Γ E → Bool
  | .frame (l,m) => orth l m
  | .plus i => decide ((D i).op = .add)
  | .timesBlank i | .timesFree i => decide ((D i).op = .mul)
  | _ => true

def Rule.ends : Rule Γ E → Node Γ E × Node Γ E
  | .frame (l,m) => (.fixed l,.fixed m)
  | .equal12 x => (fc 1 2,.master x)
  | .equal21 x => (fc 2 1,.master x)
  | .pinZero => (fp 1,.master .zero)
  | .pinOne => (fc 1 0,.master .one)
  | .blank1 x => (fp 2,.reader1 x)
  | .blank2 x => (fp 1,.reader2 x)
  | .free1 x => (fc 2 0,.reader1 x)
  | .free2 x => (fc 1 0,.reader2 x)
  | .read1 x => (.master x,.reader1 x)
  | .read2 x => (.master x,.reader2 x)
  | .main1 i => (.primary i,.reader1 (D i).first)
  | .main2 i => (.primary i,.reader2 (D i).second)
  | .cal1 i => (.calibrate i,.reader1 (D i).calFirst)
  | .cal2 i => (.calibrate i,.reader2 (D i).calSecond)
  | .plus i => (fr 2 1,.column i)
  | .timesBlank i => (fp 0,.column i)
  | .timesFree i => (fc 0 2,.column i)
  | .calibrate i => (.calibrate i,.column i)
  | .check i => (.primary i,.column i)

theorem Rule.ban (r : Rule Γ E) (a : r.active D = true) :
    Ban D (r.ends D).1 (r.ends D).2 := by
  cases r with
  | frame p => exact .frame p.1 p.2 a
  | equal12 x => exact .equal12 x
  | equal21 x => exact .equal21 x
  | pinZero => exact .pinZero
  | pinOne => exact .pinOne
  | blank1 x => exact .blank1 x
  | blank2 x => exact .blank2 x
  | free1 x => exact .free1 x
  | free2 x => exact .free2 x
  | read1 x => exact .read1 x
  | read2 x => exact .read2 x
  | main1 i => exact .main1 i
  | main2 i => exact .main2 i
  | cal1 i => exact .cal1 i
  | cal2 i => exact .cal2 i
  | plus i => exact .plus i (of_decide_eq_true a)
  | timesBlank i => exact .timesBlank i (of_decide_eq_true a)
  | timesFree i => exact .timesFree i (of_decide_eq_true a)
  | calibrate i => exact .calibrate i
  | check i => exact .check i

theorem rule_complete {x y : Node Γ E} (h : Ban D x y) :
    ∃ r : Rule Γ E, r.active D = true ∧ r.ends D = (x,y) := by
  cases h with
  | frame l m b => exact ⟨.frame (l,m),b,rfl⟩
  | equal12 x => exact ⟨.equal12 x,rfl,rfl⟩
  | equal21 x => exact ⟨.equal21 x,rfl,rfl⟩
  | pinZero => exact ⟨.pinZero,rfl,rfl⟩
  | pinOne => exact ⟨.pinOne,rfl,rfl⟩
  | blank1 x => exact ⟨.blank1 x,rfl,rfl⟩
  | blank2 x => exact ⟨.blank2 x,rfl,rfl⟩
  | free1 x => exact ⟨.free1 x,rfl,rfl⟩
  | free2 x => exact ⟨.free2 x,rfl,rfl⟩
  | read1 x => exact ⟨.read1 x,rfl,rfl⟩
  | read2 x => exact ⟨.read2 x,rfl,rfl⟩
  | main1 i => exact ⟨.main1 i,rfl,rfl⟩
  | main2 i => exact ⟨.main2 i,rfl,rfl⟩
  | cal1 i => exact ⟨.cal1 i,rfl,rfl⟩
  | cal2 i => exact ⟨.cal2 i,rfl,rfl⟩
  | plus i e => exact ⟨.plus i,decide_eq_true e,rfl⟩
  | timesBlank i e => exact ⟨.timesBlank i,decide_eq_true e,rfl⟩
  | timesFree i e => exact ⟨.timesFree i,decide_eq_true e,rfl⟩
  | calibrate i => exact ⟨.calibrate i,rfl,rfl⟩
  | check i => exact ⟨.check i,rfl,rfl⟩

variable [Enumerated Γ] [Enumerated E]

def forbidden := ((enum (Rule Γ E)).filter (Rule.active D)).map (Rule.ends D)

theorem forbidden_iff {x y : Node Γ E} : (x,y) ∈ forbidden D ↔ Ban D x y := by
  simp only [forbidden,List.mem_map,List.mem_filter,in_enum,true_and]
  constructor
  · rintro ⟨r,a,e⟩
    have h := r.ban D a
    rw [e] at h
    exact h
  · exact rule_complete D

theorem graph_iff {x y : Node Γ E} :
    (Ternary.graph D).Adj x y ↔ x ≠ y ∧ (x,y) ∉ forbidden D ∧ (y,x) ∉ forbidden D := by
  rw [forbidden_iff,forbidden_iff]
  rfl

end RankGap.Ternary.Export
