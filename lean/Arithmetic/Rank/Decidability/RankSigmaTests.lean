import Arithmetic.Rank.Decidability.RankSigmaUpdate

/-!
A complete listing of the individual failures. The fifty fixed tests
appear first, followed by the six local tests for each register.
-/
namespace RankUniversal.Postfix
open NCPoly Polynomial Machine Primrec
noncomputable section

def globalTests (ι : Type) : List (Failure ι) :=
  [.inv,.weightInv,.kill,.detect,.start₀₀,.start₀₁,
   .start₁₀,.start₁₁,.undo₀₀,.undo₀₁,.undo₁₀,.undo₁₁,
   .active₀,.active₁,.clock₀,.clock₁,.weightClock₀,.weightClock₁,
   .readUndo₀₀,.readUndo₀₁,.readUndo₁₀,.readUndo₁₁,.readA₀,.readA₁,
   .readFirst₀,.readFirst₁,.readSecond₀,.readSecond₁,.readD₀,.readD₁,
   .readClock₀₀,.readClock₀₁,.readClock₁₀,.readClock₁₁,.readWeight₀₀,.readWeight₀₁,
   .readWeight₁₀,.readWeight₁₁,.commP,.commU₀,.commU₁,.commF₀,
   .commF₁,.commJ₀,.commJ₁,.commT,.commR₀₀,.commR₀₁,
   .commR₁₀,.commR₁₁]

def localTests {ι : Type} (i : ι) : List (Failure ι) :=
  [.init i,.test i,.test' i,.step₀ i,.step₁ i,.commB i]

variable (b : Box Unit)

def tests (n : ℕ) : List (Failure (Source b n)) :=
  globalTests _ ++ (sourceList b n).flatMap localTests

set_option maxHeartbeats 3000000 in
theorem covers_tests (n : ℕ) : Covers (tests b n) := by
  have hs (i : Source b n) {t : Failure (Source b n)} (h : t ∈ localTests i) :
      t ∈ tests b n :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,covers_source b n i,h⟩)
  intro x
  cases x <;> first
    | (rename_i i; exact hs i (by simp [localTests]))
    | exact List.mem_append_left _ (by simp [globalTests])

def printTest (n : ℕ) (s : Failure (Source b n)) : Word :=
  serialize (name b n) (rel (b.closed n).slow s)

def printLocal (n : ℕ) (i : Source b n) := (localTests i).map (printTest b n)

set_option maxHeartbeats 1400000 in
theorem local_prim {α : Type*} [Primcodable α] {n : α → ℕ} {i : ∀ z, Source b (n z)}
    (h : Labelled b n i)
    (t : Render b n (fun z => (b.closed (n z)).slow.update (i z))) :
    Primrec (fun z => printLocal b (n z) (i z)) := by
  have tr : Written b n (fun z => transition (b.closed (n z)).slow (i z)) := t
  have hs := h.X.sub (Written.one b n)
  have hv := (Written.one b n).sub h.B
  have hp := Written.P b n
  have hj := Written.J₀ b n
  have hk := Written.J₁ b n
  have hz := Written.Z b n
  have hw := Written.V b n
  have hi := (h.X.mul hp).sub hp
  have ht := h.B.mul (hw.mul hs)
  have ht' := (h.C.mul hs).sub hv
  have ht₀ := (h.X.mul hj).sub (hj.mul tr)
  have ht₁ := (h.X.mul hk).sub (hk.mul tr)
  have hc := (h.B.mul (hw.mul hz)).sub (hz.mul (h.B.mul hw))
  exact list_cons.comp hi (list_cons.comp ht (list_cons.comp ht'
    (list_cons.comp ht₀ (list_cons.comp ht₁ (list_cons.comp hc (const []))))))

theorem fixed_prim (l : List (Fixed b)) :
    Primrec (fun n => l.flatMap (fun i => printLocal b n (fixed b n i))) := by
  induction l with
  | nil => exact const []
  | cons i l ih =>
    exact list_append.comp
      (local_prim b (fixed_label b _ i) (fixed_update b Primrec.id i)) ih

theorem dynamic_prim :
    Primrec (fun n => (List.range (n+1)).flatMap (fun i => printLocal b n (dynamic b n i))) :=
  list_flatMap (list_range.comp (nat_add.comp Primrec.id (const 1)))
    (Primrec₂.mk (local_prim b (dynamic_label b fst snd) (dynamic_update b fst snd)))

set_option maxHeartbeats 2000000 in
theorem global_prim :
    Primrec (fun n => (globalTests _).map (printTest b n)) := by
  exact (Primrec.const ((globalTests _).map (printTest b 0))).of_eq (fun _ => rfl)

theorem test_words :
    Primrec (fun n => (tests b n).map (printTest b n)) := by
  refine (list_append.comp (global_prim b)
    (list_append.comp (fixed_prim b Finset.univ.toList) (dynamic_prim b))).of_eq ?_
  intro n
  simp [tests,sourceList,List.map_flatMap,List.flatMap_map,printLocal]

end
end RankUniversal.Postfix
