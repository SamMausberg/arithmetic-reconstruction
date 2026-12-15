import Arithmetic.Rank.Fittings.Composition

/-!
A structured, exact lower bound.  Diagonal blocks are factored as L Q = I.
A nonedge gives both directed zero products.  Ordinary frame labels can stand
for two mutually forbidden vertices grouped by Vertex.pair.  The hypotheses
use only the designated context and selector nonedges.  The coordinate names
of this file refer to the 922-vertex graph in the accompanying proof.
-/

namespace RankGap

open Module

structure Vertex (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] where
  Q : V →ₗ[K] W
  L : W →ₗ[K] V
  diag : ∀ v, L (Q v) = v

namespace Vertex

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def forbids (a b : Vertex K V W) : Prop := ∀ v, a.L (b.Q v) = 0

def apart (a b : Vertex K V W) : Prop := a.forbids b ∧ b.forbids a

def triple (a b c : Vertex K V W) : Prop := a.apart b ∧ a.apart c ∧ b.apart c

def P (a : Vertex K V W) : End K W := a.Q ∘ₗ a.L

theorem P_id (a : Vertex K V W) : a.P * a.P = a.P := by
  ext x
  simp only [P, End.mul_apply, LinearMap.comp_apply, a.diag]

theorem P_zero {a b : Vertex K V W} (h : a.forbids b) : a.P * b.P = 0 := by
  ext x
  simp only [P, End.mul_apply, LinearMap.comp_apply, h _, map_zero, LinearMap.zero_apply]

theorem Q_inj (a : Vertex K V W) : Function.Injective a.Q := by
  intro x y h
  rw [← a.diag x, ← a.diag y, h]

def pair (a b : Vertex K V W) (h : a.apart b) : Vertex K (V × V) W where
  Q := a.Q.coprod b.Q
  L := a.L.prod b.L
  diag := by
    rintro ⟨x,y⟩
    change (a.L (a.Q x + b.Q y), b.L (a.Q x + b.Q y)) = (x,y)
    rw [map_add, map_add, a.diag, b.diag, h.1, h.2, add_zero, zero_add]

theorem pair_forbids {a b c d : Vertex K V W} (hab : a.apart b) (hcd : c.apart d)
    (hac : a.forbids c) (had : a.forbids d) (hbc : b.forbids c) (hbd : b.forbids d) :
    (pair a b hab).forbids (pair c d hcd) := by
  rintro ⟨x,y⟩
  change (a.L (c.Q x + d.Q y), b.L (c.Q x + d.Q y)) = (0,0)
  rw [map_add, map_add, hac, had, hbc, hbd, zero_add]

theorem triple_sum [FiniteDimensional K V] [FiniteDimensional K W]
    {a b c : Vertex K V W} (h : a.triple b c) (dim : 3 * finrank K V = finrank K W) :
    a.P + b.P + c.P = 1 := by
  let v : Fin 3 → Vertex K V W := ![a,b,c]
  have off : ∀ i j, i ≠ j → (v i).forbids (v j) := by
    intro i j ne
    have all : ∀ k : Axis, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases all i with rfl | rfl | rfl <;> rcases all j with rfl | rfl | rfl
    · exact (ne rfl).elim
    · exact h.1.1
    · exact h.2.1.1
    · exact h.1.2
    · exact (ne rfl).elim
    · exact h.2.2.1
    · exact h.2.1.2
    · exact h.2.2.2
    · exact (ne rfl).elim
  have sum := context_sum (fun i => (v i).Q) (fun i => (v i).L)
    (fun i => (v i).diag) off (by simpa only [Fintype.card_fin] using dim)
  rw [Fin.sum_univ_three] at sum
  exact sum

end Vertex

inductive Label
  | p : Axis → Label
  | r : Axis → Axis → Label
  | c : Axis → Axis → Label
  | b : Axis → Label
  | t : Axis → Axis → Label
  | u

open Label

/-- A frame with grouped factors.  For r, c and t, unused equal-index
entries can be filled by any anchor. -/
structure RawFrame (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] where
  v : Label → Vertex K V W
  pp : ∀ i j, i ≠ j → (v (p i)).forbids (v (p j))
  rc : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    (v (p k)).triple (v (r i j)) (v (c j i))
  bc : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    (v (b i)).triple (v (c j i)) (v (c k i))
  tb : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    (v (t i j)).triple (v (b j)) (v (c k i))
  ut : (v u).triple (v (t 2 0)) (v (t 2 1))
  first : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    (v (r i j)).forbids (v (r k j)) ∧ (v (r i j)).forbids (v (p k)) ∧
    (v (p i)).forbids (v (r k j))
  second : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    (v (b i)).forbids (v (t k i)) ∧ (v (b i)).forbids (v (c k i)) ∧
    (v (r i k)).forbids (v (t k i)) ∧ (v (r i k)).forbids (v (c k i))

structure LocalFrame (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] extends RawFrame K V W where
  supported : ∀ l x, (∑ i : Axis, (v (p i)).P ((v l).Q x)) = (v l).Q x

namespace LocalFrame

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

variable (F : LocalFrame K V W)

def put : (Axis → V) →ₗ[K] W := ∑ i, (F.v (p i)).Q ∘ₗ LinearMap.proj i

def get : W →ₗ[K] (Axis → V) := LinearMap.pi (fun i => (F.v (p i)).L)

theorem recover (l : Label) (x : V) :
    F.put (F.get ((F.v l).Q x)) = (F.v l).Q x := by
  simpa only [put, get, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.pi_apply, Vertex.P] using F.supported l x

def cut (l : Label) : Vertex K V (Axis → V) where
  Q := F.get ∘ₗ (F.v l).Q
  L := (F.v l).L ∘ₗ F.put
  diag := by
    intro x
    simp only [LinearMap.comp_apply, F.recover, (F.v l).diag]

theorem cut_zero {l m : Label} (h : (F.v l).forbids (F.v m)) :
    (F.cut l).forbids (F.cut m) := by
  intro x
  simp only [cut, LinearMap.comp_apply, F.recover, h x]

theorem cut_product {l m : Label} (h : (F.v l).forbids (F.v m)) :
    (F.cut l).P * (F.cut m).P = 0 := Vertex.P_zero (F.cut_zero h)

variable [FiniteDimensional K V]

theorem cut_sum {l m n : Label} (h : (F.v l).triple (F.v m) (F.v n)) :
    (F.cut l).P + (F.cut m).P + (F.cut n).P = 1 := by
  refine Vertex.triple_sum ⟨⟨F.cut_zero h.1.1, F.cut_zero h.1.2⟩,
    ⟨F.cut_zero h.2.1.1, F.cut_zero h.2.1.2⟩, F.cut_zero h.2.2.1, F.cut_zero h.2.2.2⟩ ?_
  simp [finrank_pi_fintype, Axis]

def frame : Frame (End K (Axis → V)) where
  p i := (F.cut (p i)).P
  r i j := (F.cut (r i j)).P
  c i j := (F.cut (c i j)).P
  b i := (F.cut (b i)).P
  t i j := (F.cut (t i j)).P
  u := (F.cut u).P
  pid _ := Vertex.P_id _
  po i j ij := F.cut_product (F.pp i j ij)
  rid _ _ _ := Vertex.P_id _
  psum i j k ij jk ik := F.cut_sum
    ⟨⟨F.pp i j ij, F.pp j i ij.symm⟩, ⟨F.pp i k ik, F.pp k i ik.symm⟩,
      F.pp j k jk, F.pp k j jk.symm⟩
  rsum i j k ij jk ik := F.cut_sum (F.rc i j k ij jk ik)
  bsum i j k ij jk ik := F.cut_sum (F.bc i j k ij jk ik)
  tsum i j k ij jk ik := F.cut_sum (F.tb i j k ij jk ik)
  usum := F.cut_sum F.ut
  first := by
    intro i j k ij jk ik
    obtain ⟨a, b', c'⟩ := F.first i j k ij jk ik
    exact ⟨F.cut_product a, F.cut_product b', F.cut_product c'⟩
  second := by
    intro i j k ij jk ik
    obtain ⟨a, b', c', d⟩ := F.second i j k ij jk ik
    exact ⟨F.cut_product a, F.cut_product b', F.cut_product c', F.cut_product d⟩

theorem graph (i j : Axis) :
    HasGraph K (fun x y => (F.v u).L ((F.v (p i)).Q x + (F.v (p j)).Q y) = 0) := by
  have onAxis (a : Axis) (x : V) : F.frame.p a ((F.cut (p a)).Q x) = (F.cut (p a)).Q x := by
    change (F.cut (p a)).Q ((F.cut (p a)).L ((F.cut (p a)).Q x)) = _
    rw [Vertex.diag]
  have g := frame_kernel K F.frame i j (F.cut u).L (F.cut u).Q rfl
    (F.cut (p i)).Q (F.cut (p j)).Q (Vertex.Q_inj _) (Vertex.Q_inj _)
    (onAxis i) (onAxis j)
  simpa only [cut, LinearMap.comp_apply, map_add F.put, F.recover] using g

end LocalFrame

abbrev Four := Fin 4

/-- The split equality is a bookkeeping identity.  For an ordinary frame,
the three axes and one exterior axis reorder the four global pairs. For a
small frame, the three subaxes and five exterior subaxes reorder the eight
underlying vertices. No saturation is required for the equality. -/
structure Anchored {K U W : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup W] [Module K W] (a : Four → Vertex K U W)
    (V : Type*) [AddCommGroup V] [Module K V] (n : ℕ) extends RawFrame K V W where
  outside : Fin n → Vertex K V W
  split : ∀ w, (∑ i : Axis, (v (p i)).P w) + (∑ i, (outside i).P w) = ∑ i, (a i).P w
  ban : ∀ i l, (outside i).forbids (v l)

namespace Anchored

variable {K V U W : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
  {a : Four → Vertex K U W} {n : ℕ}

def restrict (F : Anchored a V n) (full : ∀ w, (∑ i, (a i).P w) = w) :
    LocalFrame K V W where
  toRawFrame := F.toRawFrame
  supported := by
    intro l x
    have h := F.split ((F.v l).Q x)
    have vanish : (∑ i, (F.outside i).P ((F.v l).Q x)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      change (F.outside i).Q ((F.outside i).L ((F.v l).Q x)) = 0
      rw [F.ban, map_zero]
    rw [vanish, add_zero, full] at h
    exact h

end Anchored

section Selectors

variable {K V U W : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]

def wire (a b : Vertex K U W) (s : W →ₗ[K] U) (x y : U) : Prop :=
  s (a.Q x + b.Q y) = 0

structure Ordinary (a : Four → Vertex K U W) (i j k : Four) (s : W →ₗ[K] U) where
  f : Anchored a U 1
  target : Axis
  src : (f.v (p 0)).Q = (a i).Q
  dst : (f.v (p target)).Q = (a j).Q
  read : (f.v u).L = s
  ext : ∀ x, s ((a k).Q x) = 0

theorem Ordinary.graph [FiniteDimensional K U]
    {a : Four → Vertex K U W} {i j k : Four} {s : W →ₗ[K] U}
    (o : Ordinary a i j k s) (full : ∀ w, (∑ i, (a i).P w) = w) :
    HasGraph K (wire (a i) (a j) s) := by
  have h := (o.f.restrict full).graph 0 o.target
  change HasGraph K (fun x y => (o.f.v u).L
    ((o.f.v (p 0)).Q x + (o.f.v (p o.target)).Q y) = 0) at h
  rw [o.src, o.dst, o.read] at h
  exact h

def route {X : Type*} (flip : Bool) (x : X × X) := if flip then x.swap else x

/-- The two smaller frames use source index 0, target 2, auxiliary 1.
All four off-diagonal conditions come from exterior anchor nonedges. -/
structure Fine (a : Four → Vertex K (V × V) W) (flip : Bool) (s : W →ₗ[K] (V × V)) where
  f : Anchored a V 5
  g : Anchored a V 5
  src : ∀ x, (a 1).Q x = (f.v (p 0)).Q x.1 + (g.v (p 0)).Q x.2
  dst : ∀ x, (a 2).Q x =
    (f.v (p 2)).Q (route flip x).1 + (g.v (p 2)).Q (route flip x).2
  read : ∀ w, s w = ((f.v u).L w, (g.v u).L w)
  fg0 : (f.v u).forbids (g.v (p 0))
  fg2 : (f.v u).forbids (g.v (p 2))
  gf0 : (g.v u).forbids (f.v (p 0))
  gf2 : (g.v u).forbids (f.v (p 2))
  ext : ∀ x, s ((a 0).Q x) = 0

def little (f : RawFrame K V W) (x y : V) : Prop :=
  (f.v u).L ((f.v (p 0)).Q x + (f.v (p 2)).Q y) = 0

theorem Fine.relation {a : Four → Vertex K (V × V) W} {flip : Bool}
    {s : W →ₗ[K] (V × V)} (d : Fine a flip s) :
    wire (a 1) (a 2) s = fun x y =>
      little d.f.toRawFrame x.1 (route flip y).1 ∧
      little d.g.toRawFrame x.2 (route flip y).2 := by
  funext x y
  dsimp only [wire, little]
  rw [d.read, d.src, d.dst, Prod.ext_iff]
  simp only [map_add, d.fg0 _, d.fg2 _, d.gf0 _, d.gf2 _, zero_add, add_zero,
    Prod.fst_zero, Prod.snd_zero]

/-- Both vertices of a test packed into one. -/
def TestColumns (aux : Vertex K U W) (s t u' : W →ₗ[K] U) : Prop :=
  ∃ q : Vertex K U W, aux.forbids q ∧ (∀ v, s (q.Q v) = 0) ∧
    (∀ v, t (q.Q v) = 0) ∧ (∀ v, u' (q.Q v) = 0)

theorem projected_test {a : Four → Vertex K U W} {s t u' : W →ₗ[K] U}
    (full : ∀ w, (∑ i, (a i).P w) = w)
    (hs : ∀ v, s ((a 2).Q v) = 0) (ht : ∀ v, t ((a 0).Q v) = 0)
    (hu : ∀ v, u' ((a 1).Q v) = 0)
    (pass : TestColumns (a 3) s t u') :
    FullTest K (wire (a 0) (a 1) s) (wire (a 1) (a 2) t) (wire (a 0) (a 2) u') := by
  obtain ⟨q, aux, h₁, h₂, h₃⟩ := pass
  let X := (a 0).L ∘ₗ q.Q
  let Y := (a 1).L ∘ₗ q.Q
  let Z := (a 2).L ∘ₗ q.Q
  have dec (v) : (a 0).Q (X v) + (a 1).Q (Y v) + (a 2).Q (Z v) = q.Q v := by
    have h := full (q.Q v)
    rw [Fin.sum_univ_four] at h
    have vanish : (a 3).P (q.Q v) = 0 := by
      change (a 3).Q ((a 3).L (q.Q v)) = 0
      rw [aux, map_zero]
    rw [vanish, add_zero] at h
    exact h
  refine ⟨X, Y, Z, ?_, ?_, ?_, ?_⟩
  · intro v hx hy hz
    have h := dec v
    rw [hx, hy, hz, map_zero, map_zero, map_zero, zero_add, zero_add] at h
    exact q.Q_inj (h.symm.trans (map_zero _).symm)
  · intro v
    have h := h₁ v
    rw [← dec v, map_add, hs, add_zero] at h
    exact h
  · intro v
    have h := h₂ v
    rw [← dec v, add_assoc, map_add, ht, zero_add] at h
    exact h
  · intro v
    have h := h₃ v
    rw [← dec v, map_add, map_add, hu, add_zero] at h
    exact (map_add u' _ _).trans h

end Selectors

open Letter

/-- Reduced data of a fitting.  Letters are indexed by the same alphabet on
each of the three ordered pairs. Any unused entries are filled by aliasing
one ordinary letter of that pair. The 17 tests never inspect those entries. -/
structure FactorData (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] where
  a : Four → Vertex K (V × V) W
  off : ∀ i j, i ≠ j → (a i).forbids (a j)
  x : Letter → W →ₗ[K] (V × V)
  y : Letter → W →ₗ[K] (V × V)
  z : Letter → W →ₗ[K] (V × V)
  wireX : ∀ i, Ordinary a 0 1 2 (x i)
  wireY : ∀ i, i ≠ ref → i ≠ R → Ordinary a 1 2 0 (y i)
  wireZ : ∀ i, Ordinary a 0 2 1 (z i)
  straight : Fine a false (y ref)
  crossed : Fine a true (y R)
  tests : ∀ i j k, Check i j k → TestColumns (a 3) (x i) (y j) (z k)

namespace FactorData

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Nontrivial V] [FiniteDimensional K V] [FiniteDimensional K W]

/-- A model in exactly the anchor dimension is impossible over any field. -/
theorem impossible (M : FactorData K V W)
    (tight : Fintype.card Four * finrank K (V × V) = finrank K W) : False := by
  have total := context_sum (fun i => (M.a i).Q) (fun i => (M.a i).L)
    (fun i => (M.a i).diag) M.off tight
  have full (w : W) : (∑ i, (M.a i).P w) = w := by
    have t := DFunLike.congr_fun total w
    rw [LinearMap.sum_apply, End.one_apply] at t
    exact t
  have exterior (i) (x) : M.y i ((M.a 0).Q x) = 0 := by
    by_cases e : i = ref
    · rw [e]
      exact M.straight.ext x
    by_cases f : i = R
    · rw [f]
      exact M.crossed.ext x
    exact (M.wireY i e f).ext x
  refine no_tight_model K
    (fun i => wire (M.a 0) (M.a 1) (M.x i))
    (fun i => wire (M.a 1) (M.a 2) (M.y i))
    (fun i => wire (M.a 0) (M.a 2) (M.z i))
    (fun i => (M.wireX i).graph full)
    (fun i => (M.wireZ i).graph full)
    (fun i e f => (M.wireY i e f).graph full)
    (little M.straight.f.toRawFrame) (little M.straight.g.toRawFrame)
    (little M.crossed.f.toRawFrame) (little M.crossed.g.toRawFrame)
    ((M.straight.f.restrict full).graph 0 2) ((M.straight.g.restrict full).graph 0 2)
    ((M.crossed.f.restrict full).graph 0 2) ((M.crossed.g.restrict full).graph 0 2)
    M.straight.relation M.crossed.relation ?_
  intro i j k h
  exact projected_test full (M.wireX i).ext (exterior j) (M.wireZ k).ext (M.tests i j k h)

/-- The factorization dimension is at least 8N+1 for nonzero block size N. -/
theorem bound (M : FactorData K V W) : 8 * finrank K V + 1 ≤ finrank K W := by
  have le := anchor_bound (fun i => (M.a i).Q) (fun i => (M.a i).L)
    (fun i => (M.a i).diag) M.off
  have lt := lt_of_le_of_ne le M.impossible
  rw [show Fintype.card Four = 4 from Fintype.card_fin 4, finrank_prod] at lt
  omega

end FactorData

end RankGap
