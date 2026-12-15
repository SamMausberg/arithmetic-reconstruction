import Arithmetic.Rank.Fittings.Graph

/-!
Construct the anchored factor data of Structured.lean directly from a fitting
of the graph enumerated by Graph.lean.  Every use of a nonedge invokes one
typed rule. No operator, dimension or support hypothesis is added.
-/

namespace RankGap.Graph922

open RankGap Letter Label Node Vertex Module

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem orth_comm (l m : Slot) (h : orth l m = true) : orth m l = true := by
  unfold orth at *
  exact decide_eq_true ((of_decide_eq_true h).symm)

def tripleOK (l m n : Label) : Bool :=
  orth (slot l) (slot m) && orth (slot l) (slot n) && orth (slot m) (slot n)

theorem triple_of_ok (d : Slot → Vertex K V W)
    (h : ∀ i j, orth i j = true → (d i).forbids (d j))
    (l m n : Label) (ok : tripleOK l m n = true) :
    (d (slot l)).triple (d (slot m)) (d (slot n)) := by
  simp only [tripleOK, Bool.and_eq_true] at ok
  obtain ⟨⟨a,b'⟩,c'⟩ := ok
  exact ⟨⟨h _ _ a, h _ _ (orth_comm _ _ a)⟩, ⟨h _ _ b', h _ _ (orth_comm _ _ b')⟩,
    h _ _ c', h _ _ (orth_comm _ _ c')⟩

set_option maxHeartbeats 1500000 in
def raw (d : Slot → Vertex K V W)
    (h : ∀ i j, orth i j = true → (d i).forbids (d j)) :
    RawFrame K V W where
  v l := d (slot l)
  pp i j ij := h _ _ ((by decide : ∀ i j : Axis, i ≠ j →
    orth (slot (p i)) (slot (p j)) = true) i j ij)
  rc i j k ij jk ik := triple_of_ok d h _ _ _
    ((by decide : ∀ i j k : Axis, i ≠ j → j ≠ k → i ≠ k →
      tripleOK (p k) (r i j) (c j i) = true) i j k ij jk ik)
  bc i j k ij jk ik := triple_of_ok d h _ _ _
    ((by decide : ∀ i j k : Axis, i ≠ j → j ≠ k → i ≠ k →
      tripleOK (b i) (c j i) (c k i) = true) i j k ij jk ik)
  tb i j k ij jk ik := triple_of_ok d h _ _ _
    ((by decide : ∀ i j k : Axis, i ≠ j → j ≠ k → i ≠ k →
      tripleOK (t i j) (b j) (c k i) = true) i j k ij jk ik)
  ut := triple_of_ok d h u (t 2 0) (t 2 1) (by decide)
  first := by
    intro i j k ij jk ik
    have ok : ∀ i j k : Axis, i ≠ j → j ≠ k → i ≠ k →
      orth (slot (r i j)) (slot (r k j)) = true ∧
      orth (slot (r i j)) (slot (p k)) = true ∧
      orth (slot (p i)) (slot (r k j)) = true := by decide
    obtain ⟨a,b',c'⟩ := ok i j k ij jk ik
    exact ⟨h _ _ a, h _ _ b', h _ _ c'⟩
  second := by
    intro i j k ij jk ik
    have ok : ∀ i j k : Axis, i ≠ j → j ≠ k → i ≠ k →
      orth (slot (b i)) (slot (t k i)) = true ∧
      orth (slot (b i)) (slot (c k i)) = true ∧
      orth (slot (r i k)) (slot (t k i)) = true ∧
      orth (slot (r i k)) (slot (c k i)) = true := by decide
    obtain ⟨a,b',c',d'⟩ := ok i j k ij jk ik
    exact ⟨h _ _ a, h _ _ b', h _ _ c', h _ _ d'⟩

namespace Fitting

variable {v : Node → Vertex K V W} (fit : Fitting v)
include fit

theorem base (a b' : Coord) (h : a ≠ b') : (v (w a)).apart (v (w b')) :=
  fit (.anchors (a,b')) (decide_eq_true h)

def axis (i : Four) : Vertex K (V × V) W :=
  pair (v (w (i,false))) (v (w (i,true))) (fit.base _ _ (by simp))

theorem axis_off (i j : Four) (ij : i ≠ j) : (fit.axis i).forbids (fit.axis j) := by
  apply pair_forbids
  all_goals exact (fit.base _ _ (by simp [ij])).1

theorem arm_twin (k : Key) (l : Slot) : (v (ord k l false)).apart (v (ord k l true)) :=
  fit (.twin (k,l)) rfl

def packed (k : Key) (l : Slot) := pair _ _ (fit.arm_twin k l)

theorem packed_off (k : Key) (l m : Slot) (h : orth l m = true) :
    (fit.packed k l).forbids (fit.packed k m) := by
  apply pair_forbids
  · exact (fit (.inside (k,l,m,false,false)) h).1
  · exact (fit (.inside (k,l,m,false,true)) h).1
  · exact (fit (.inside (k,l,m,true,false)) h).1
  · exact (fit (.inside (k,l,m,true,true)) h).1

theorem packed_exterior (k : Key) (l : Slot) :
    (fit.packed k l).apart (fit.axis (exterior (side k))) := by
  constructor
  · apply pair_forbids
    · exact (fit (.outside (k,l,false,false)) rfl).1
    · exact (fit (.outside (k,l,false,true)) rfl).1
    · exact (fit (.outside (k,l,true,false)) rfl).1
    · exact (fit (.outside (k,l,true,true)) rfl).1
  · apply pair_forbids
    · exact (fit (.outside (k,l,false,false)) rfl).2
    · exact (fit (.outside (k,l,true,false)) rfl).2
    · exact (fit (.outside (k,l,false,true)) rfl).2
    · exact (fit (.outside (k,l,true,true)) rfl).2

def bigFrame (k : Key) : Anchored fit.axis (V × V) 1 where
  toRawFrame := raw (fit.packed k) (fit.packed_off k)
  outside _ := fit.axis (exterior (side k))
  split := by
    intro q
    change (∑ i : Axis, (fit.axis (axisAt (side k) i)).P q) +
      (∑ _ : Fin 1, (fit.axis (exterior (side k))).P q) = _
    rw [Fin.sum_univ_three, Fin.sum_univ_one, Fin.sum_univ_four]
    cases side k
    · change (fit.axis 0).P q + (fit.axis 3).P q + (fit.axis 1).P q + (fit.axis 2).P q = _
      abel
    · change (fit.axis 1).P q + (fit.axis 3).P q + (fit.axis 2).P q + (fit.axis 0).P q = _
      abel
    · change (fit.axis 0).P q + (fit.axis 2).P q + (fit.axis 3).P q + (fit.axis 1).P q = _
      abel
  ban i l := (fit.packed_exterior k (slot l)).2

def row (s : Bool → Node) := (v (s false)).L.prod (v (s true)).L

def mainWire (k : Key) (i j e : Four) (target : Axis) (src : axisAt (side k) 0 = i)
    (dst : axisAt (side k) target = j) (ext : exterior (side k) = e) :
    Ordinary fit.axis i j e (row (v := v) (ord k (.inr .u))) where
  f := fit.bigFrame k
  target := target
  src := by subst i; rfl
  dst := by subst j; rfl
  read := rfl
  ext := by
    subst e
    exact (fit.packed_exterior k (.inr .u)).1

def wireX (i : Letter) : Ordinary fit.axis 0 1 2 (row (v := v) (selX i)) :=
  fit.mainWire (keyX i) 0 1 2 2 (by cases i <;> rfl)
    (by cases i <;> rfl) (by cases i <;> rfl)

def wireZ (i : Letter) : Ordinary fit.axis 0 2 1 (row (v := v) (selZ i)) :=
  fit.mainWire (keyZ i) 0 2 1 1 (by cases i <;> rfl)
    (by cases i <;> rfl) (by cases i <;> rfl)

def wireY (i : Letter) (h : i ≠ ref) (g : i ≠ R) :
    Ordinary fit.axis 1 2 0 (row (v := v) (selY i)) := by
  have eq : selY i = ord (keyY i) (.inr .u) := by
    cases i <;> first | rfl | exact (h rfl).elim | exact (g rfl).elim
  rw [eq]
  exact fit.mainWire (keyY i) 1 2 0 2 (by cases i <;> rfl)
    (by cases i <;> rfl) (by cases i <;> rfl)

theorem axis_expand (i : Four) (q : W) :
    (fit.axis i).P q = (v (w (i,false))).P q + (v (w (i,true))).P q := rfl

def smallFrame (f h : Bool) : Anchored fit.axis V 5 where
  toRawFrame := raw (fun l => v (tiny f h l))
    (fun l m orth' => (fit (.small (f,h,l,m)) orth').1)
  outside i := v (w (other f h i))
  split := by
    intro q
    change (∑ i : Axis, (v (w (subaxis f h i))).P q) +
      (∑ i : Fin 5, (v (w (other f h i))).P q) = _
    rw [Fin.sum_univ_three, Fin.sum_univ_five, Fin.sum_univ_four]
    simp only [fit.axis_expand]
    cases f <;> cases h <;> simp [subaxis, other, target] <;> abel
  ban i l := (fit (.smallOut (f,h,slot l,i)) rfl).2

theorem small_other (f h : Bool) (i : Fin 5) :
    (v (fine (f,h,.u))).forbids (v (w (other f h i))) :=
  (fit (.smallOut (f,h,.inr .u,i)) rfl).1

theorem smaller_ext (f : Bool) (x : V × V) :
    row (v := v) (fun h => fine (f,h,.u)) ((fit.axis 0).Q x) = 0 := by
  let y := (v (w (0,false))).Q x.1 + (v (w (0,true))).Q x.2
  have van (h) : (v (fine (f,h,.u))).L y = 0 := by
    unfold y
    rw [map_add]
    exact (congrArg₂ (· + ·) (fit.small_other f h 0 x.1)
      (fit.small_other f h 1 x.2)).trans (zero_add _)
  exact Prod.ext (van false) (van true)

def fineWire (f : Bool) :
    Fine fit.axis f (row (v := v) (fun h => fine (f,h,.u))) where
  f := fit.smallFrame f false
  g := fit.smallFrame f true
  src := by intro x; rfl
  dst := by
    intro x
    cases f
    · rfl
    · exact add_comm _ _
  read := by intro x; rfl
  fg0 := fit.small_other f false 2
  fg2 := by cases f <;> exact fit.small_other _ false 3
  gf0 := fit.small_other f true 2
  gf2 := by cases f <;> exact fit.small_other _ true 3
  ext := fit.smaller_ext f

theorem test_twin (s : Case) : (v (test (s,false))).apart (v (test (s,true))) :=
  fit (.testTwin s) rfl

def packedTest (s : Case) := pair _ _ (fit.test_twin s)

theorem test_zero (s : Case) (d : Bool → Node)
    (h : ∀ a b', (v (test (s,a))).apart (v (d b'))) (x : V × V) :
    row (v := v) d ((fit.packedTest s).Q x) = 0 := by
  let y := (v (test (s,false))).Q x.1 + (v (test (s,true))).Q x.2
  have van (b') : (v (d b')).L y = 0 := by
    unfold y
    rw [map_add, (h false b').2, (h true b').2, zero_add]
  exact Prod.ext (van false) (van true)

theorem tests (s : Case) :
    TestColumns (fit.axis 3) (row (v := v) (selX (triple s).1))
      (row (v := v) (selY (triple s).2.1)) (row (v := v) (selZ (triple s).2.2)) :=
  ⟨fit.packedTest s,
    fit.test_zero s (fun h => w (3,h)) (fun a b' => fit (.aux (s,a,b')) rfl),
    fit.test_zero s _ (fun a b' => fit (.x (s,a,b')) rfl),
    fit.test_zero s _ (fun a b' => fit (.y (s,a,b')) rfl),
    fit.test_zero s _ (fun a b' => fit (.z (s,a,b')) rfl)⟩

omit fit in
theorem case_of_check {i j k} (h : Check i j k) : ∃ s, triple s = (i,j,k) := by
  cases h
  · exact ⟨.a1a,rfl⟩
  · exact ⟨.c1c,rfl⟩
  · exact ⟨.t1t,rfl⟩
  · exact ⟨.d1d,rfl⟩
  · exact ⟨.iaa,rfl⟩
  · exact ⟨.icc,rfl⟩
  · exact ⟨.itt,rfl⟩
  · exact ⟨.idd,rfl⟩
  · exact ⟨.aad,rfl⟩
  · exact ⟨.ate,rfl⟩
  · exact ⟨.tde,rfl⟩
  · exact ⟨.cdh,rfl⟩
  · exact ⟨.dch,rfl⟩
  · exact ⟨.acf,rfl⟩
  · exact ⟨.cag,rfl⟩
  · exact ⟨.g1g,rfl⟩
  · exact ⟨.grf,rfl⟩

def factors : FactorData K V W where
  a := fit.axis
  off := fit.axis_off
  x i := row (v := v) (selX i)
  y i := row (v := v) (selY i)
  z i := row (v := v) (selZ i)
  wireX := fit.wireX
  wireY := fit.wireY
  wireZ := fit.wireZ
  straight := fit.fineWire false
  crossed := fit.fineWire true
  tests := by
    intro i j k h
    obtain ⟨s,eq⟩ := case_of_check h
    have g := fit.tests s
    rw [eq] at g
    exact g

/-- All fields, all nonzero finite block spaces, every fitting of this graph. -/
theorem lower [Nontrivial V] [FiniteDimensional K V] [FiniteDimensional K W] :
    8 * finrank K V + 1 ≤ finrank K W := fit.factors.bound

end Fitting
end RankGap.Graph922
