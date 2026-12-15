import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-!
# Five marked directions per hole

Proposition 107.2 uses the opposite edges of a tetrahedron. Use the path
12, 23, 34 as a basis on the left and the reversed list on the right.
The first coordinate on either side belongs to the original matrix.
The two remaining coordinates on either side are private to one hole.
-/

namespace SixDirections

open Matrix Module
open scoped Classical
noncomputable section

variable {K N R C H : Type*} [Field K]

/-- Coordinates of the output edges 13, 14, 23, 24, 34 in that order. -/
def outEdge (K : Type*) [Field K] : Fin 5 → Fin 3 → K :=
  ![![1,1,0], ![1,1,1], ![0,1,0], ![0,1,1], ![0,0,1]]

/-- The opposite edges 24, 23, 14, 13, 12. -/
def rowEdge (K : Type*) [Field K] : Fin 5 → Fin 3 → K :=
  ![![1,1,0], ![0,1,0], ![1,1,1], ![0,1,1], ![0,0,1]]

abbrev Block (N K : Type*) := Matrix N N K

section Local

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- A vector on an edge, with vector-valued coefficients. -/
def edge (p : Fin 4 × Fin 4) (u : V) (i : Fin 4) : V :=
  (if i = p.1 then u else 0) - (if i = p.2 then u else 0)

/-- The exceptional value none denotes the original direction 12. -/
def leftPair : Option (Fin 5) → Fin 4 × Fin 4
  | none => (0,1)
  | some s => ![(0,2), (0,3), (1,2), (1,3), (2,3)] s

def rightPair : Option (Fin 5) → Fin 4 × Fin 4
  | none => (2,3)
  | some s => ![(1,3), (1,2), (0,3), (0,2), (0,1)] s

private lemma endpoints : ∀ a b : Fin 4, a ≠ b → ∃ s : Option (Fin 5),
    (leftPair s).1 ≠ (leftPair s).2 ∧ (rightPair s).1 ≠ (rightPair s).2 ∧
    (∀ i, i = (leftPair s).1 ∨ i = (leftPair s).2 ↔ i = a ∨ i = b) ∧
    (∀ i, i = (rightPair s).1 ∨ i = (rightPair s).2 ↔ i ≠ a ∧ i ≠ b) := by
  decide

private lemma two_entries (x : Fin 4 → V) (hx : x ≠ 0) (hs : ∑ i, x i = 0) :
    1 < (Finset.univ.filter fun i => x i ≠ 0).card := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  by_contra h
  have hz (j : Fin 4) (hji : j ≠ i) : x j = 0 := by
    by_contra hn
    exact h (Finset.one_lt_card.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩,
      i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hji⟩)
  rw [Finset.sum_eq_single i (fun j _ hji => hz j hji) (by simp)] at hs
  exact hi hs

private lemma on_edge (x : Fin 4 → V) (hs : ∑ i, x i = 0) (p : Fin 4 × Fin 4)
    (hne : p.1 ≠ p.2) (hsupp : ∀ i, x i ≠ 0 → i = p.1 ∨ i = p.2) :
    x = edge p (x p.1) := by
  have he (i : Fin 4) :
      x i = (if i = p.1 then x p.1 else 0) + (if i = p.2 then x p.2 else 0) := by
    by_cases h : i = p.1
    · simp [h, hne]
    by_cases h' : i = p.2
    · simp [h', Ne.symm hne]
    have hz : x i = 0 := by
      by_contra hn
      exact (hsupp i hn).elim h h'
    simp [h, h', hz]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i)
  rw [hs, Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at hsum
  have hb := eq_neg_of_add_eq_zero_right hsum.symm
  funext i
  rw [he i, edge, hb]
  by_cases h : i = p.2 <;> simp [h, sub_eq_add_neg]

/-- Zero sums and the four diagonal prohibitions leave exactly the six
ordered pairs of opposite edges. The coefficient spaces may differ. -/
theorem six_directions (x : Fin 4 → V) (y : Fin 4 → W) (hx : x ≠ 0) (hy : y ≠ 0)
    (sx : ∑ i, x i = 0) (sy : ∑ i, y i = 0) (hd : ∀ i, x i = 0 ∨ y i = 0) :
    ∃ (s : Option (Fin 5)) (u : V) (v : W),
      x = edge (leftPair s) u ∧ y = edge (rightPair s) v := by
  let S := Finset.univ.filter fun i => x i ≠ 0
  have hs : 1 < S.card := two_entries x hx sx
  have hc : 1 < Sᶜ.card := by
    refine (two_entries y hy sy).trans_le (Finset.card_le_card ?_)
    intro i hi
    refine Finset.mem_compl.mpr fun hm =>
      (hd i).elim (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp hi).2
  rw [Finset.card_compl, Fintype.card_fin] at hc
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp (show S.card = 2 by omega)
  obtain ⟨s, hl, hr, hp, hq⟩ := endpoints a b hab
  refine ⟨s,_,_,on_edge x sx _ hl ?_,on_edge y sy _ hr ?_⟩
  · intro i hi
    have hm : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    apply (hp i).mpr
    simpa only [he, Finset.mem_insert, Finset.mem_singleton] using hm
  · intro i hi
    have hm : i ∉ S := fun h => (Finset.mem_filter.mp h).2 ((hd i).resolve_right hi)
    apply (hq i).mpr
    simpa only [he, Finset.mem_insert, Finset.mem_singleton, not_or] using hm

end Local

section Paths

variable {V : Type*} [AddCommGroup V]

/-- The first three partial sums are the coordinates in the path basis. -/
def path (x : Fin 4 → V) : Fin 3 → V := ![x 0, x 0 + x 1, x 0 + x 1 + x 2]

def reversePath (x : Fin 4 → V) : Fin 3 → V := ![x 0 + x 1 + x 2, x 0 + x 1, x 0]

def direction (s : Fin 5) (u : V) := path (edge (leftPair (some s)) u)

lemma output_coords [Module K V] (s : Fin 5) (u : V) (i : Fin 3) :
    direction s u i = outEdge K s i • u := by
  fin_cases s <;> fin_cases i <;> simp [direction, path, edge, leftPair, outEdge]

lemma row_coords [Module K V] (s : Fin 5) (u : V) (i : Fin 3) :
    reversePath (edge (rightPair (some s)) u) i = rowEdge K s i • u := by
  fin_cases s <;> fin_cases i <;> simp [reversePath, edge, rightPair, rowEdge]

lemma core_coords (u : V) :
    path (edge (leftPair none) u) = ![u,0,0] ∧
      reversePath (edge (rightPair none) u) = ![u,0,0] := by
  simp [path, reversePath, edge, leftPair, rightPair]

private def mask : Fin 5 → Fin 3 → Bool :=
  ![![true,true,false], ![true,true,true], ![false,true,false],
    ![false,true,true], ![false,false,true]]

private lemma mask_iff (s : Fin 5) {u : V} (hu : u ≠ 0) (i : Fin 3) :
    direction s u i ≠ 0 ↔ mask s i = true := by
  fin_cases s <;> fin_cases i <;> simp [direction, path, edge, leftPair, mask, hu]

private lemma private_bit : ∀ s, ∃ i : Fin 2, mask s i.succ = true := by decide

private lemma unique_mask :
    ∀ s t, (∀ i, mask s i = true ↔ mask t i = true) → s = t := by decide

/-- The marker output is placed at the indicated common row and the
two private rows of its hole. -/
def marker (p : H → R × C) (h : H) (s : Fin 5) (u : V) :
    (R ⊕ (H × Fin 2)) → V
  | .inl r => if r = (p h).1 then direction s u 0 else 0
  | .inr (g,i) => if g = h then direction s u i.succ else 0

lemma marker_private (p : H → R × C) (h : H) (s : Fin 5) {u : V} (hu : u ≠ 0) :
    ∃ i, marker p h s u (.inr (h,i)) ≠ 0 := by
  obtain ⟨i, hi⟩ := private_bit s
  exact ⟨i, by simpa [marker] using (mask_iff s hu _).mpr hi⟩

lemma marker_zero (p : H → R × C) (h : H) (s : Fin 5) :
    marker p h s (0 : V) = 0 := by
  have hz : direction s (0 : V) = 0 := by simp [direction, path, edge]
  funext i
  rcases i with r | ⟨g,k⟩ <;> simp [marker, hz]

/-- A nonzero output can serve at most one marker. Distinct holes may
use the same common row or the same common column. -/
theorem marker_unique (p : H → R × C) {h g : H} {s t : Fin 5} {u v : V}
    (hn : marker p h s u ≠ 0) (he : marker p h s u = marker p g t v) :
    h = g ∧ s = t := by
  have hu : u ≠ 0 := fun hz => hn (hz ▸ marker_zero p h s)
  have hv : v ≠ 0 := fun hz => hn (he.trans (hz ▸ marker_zero p g t))
  obtain ⟨i, hi⟩ := marker_private p h s hu
  have hsame : h = g := by
    by_contra hh
    rw [he] at hi
    simp [marker,hh] at hi
  subst g
  refine ⟨rfl, unique_mask s t (fun j => ?_)⟩
  have he' : direction s u j = direction t v j := by
    cases j using Fin.cases with
    | zero => simpa [marker] using congrFun he (.inl (p h).1)
    | succ k => simpa [marker] using congrFun he (.inr (h,k))
  rw [← mask_iff s hu, ← mask_iff t hv, he']

end Paths

section Classification

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

def differences (z : Fin 3 → V) : Fin 4 → V :=
  ![z 0, z 1 - z 0, z 2 - z 1, -z 2]

def backwards (z : Fin 3 → V) : Fin 3 → V := ![z 2,z 1,z 0]

lemma differences_sum (z : Fin 3 → V) : ∑ i, differences z i = 0 := by
  simp [Fin.sum_univ_succ, differences]
  abel

lemma path_inverse (z : Fin 3 → V) : path (differences z) = z := by
  funext i
  fin_cases i <;> simp [path, differences]

lemma reverse_inverse (z : Fin 3 → V) :
    reversePath (differences (backwards z)) = z := by
  funext i
  fin_cases i <;> simp [reversePath, differences, backwards]

abbrev Side (R H V : Type*) := (R ⊕ (H × Fin 2)) → V

def triple (r : H → R) (h : H) (x : Side R H V) : Fin 3 → V :=
  ![x (.inl (r h)), x (.inr (h,0)), x (.inr (h,1))]

def place (r : H → R) (h : H) (z : Fin 3 → V) : Side R H V
  | .inl i => if i = r h then z 0 else 0
  | .inr (g,i) => if g = h then z i.succ else 0

def Private (z : Fin 3 → V) : Prop := z 1 ≠ 0 ∨ z 2 ≠ 0

def Pure (x : Side R H V) : Prop := ∀ h i, x (.inr (h,i)) = 0

lemma private_ne {z : Fin 3 → V} (h : Private z) : z ≠ 0 := by
  rintro rfl
  simp [Private] at h

lemma confined_ne (r : H → R) (h : H) {x : Side R H V} (hx : x ≠ 0)
    (he : x = place r h (triple r h x)) : triple r h x ≠ 0 := by
  intro hz
  rw [hz] at he
  apply hx
  rw [he]
  funext i
  rcases i with i | ⟨g,i⟩ <;> simp [place]

lemma find_private (r : H → R) (x : Side R H V) (hx : ¬ Pure x) :
    ∃ h, Private (triple r h x) := by
  unfold Pure at hx
  push_neg at hx
  obtain ⟨h,i,hi⟩ := hx
  refine ⟨h, ?_⟩
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr hi

def opposite (s : Fin 5) (v : W) := reversePath (edge (rightPair (some s)) v)

lemma direction_private (s : Fin 5) {u : V} (hu : u ≠ 0) : Private (direction s u) := by
  fin_cases s <;> simp [Private, direction, path, edge, leftPair, hu]

lemma opposite_private (s : Fin 5) {v : W} (hv : v ≠ 0) : Private (opposite s v) := by
  fin_cases s <;> simp [Private, opposite, reversePath, edge, rightPair, hv]

/-- The two support restrictions and the four diagonal prohibitions on
the unmarked part of a term. Confinement means that extending the
projection to the triple by zero recovers the original vector. -/
def Allowed (r : H → R) (c : H → C) (y : Side R H V) (x : Side C H W) : Prop :=
  ∀ h, (Private (triple r h y) → x = place c h (triple c h x)) ∧
    (Private (triple c h x) → y = place r h (triple r h y)) ∧
    ∀ i, differences (triple r h y) i = 0 ∨
      differences (backwards (triple c h x)) i = 0

/-- Every allowed nonzero unmarked term is pure core or belongs to a
single pair of opposite noncore edges at one hole. -/
theorem classify (r : H → R) (c : H → C) {y : Side R H V} {x : Side C H W}
    (hy : y ≠ 0) (hx : x ≠ 0) (ha : Allowed r c y x) :
    (Pure y ∧ Pure x) ∨ ∃ (h : H) (s : Fin 5) (u : V) (v : W),
      y = place r h (direction s u) ∧ x = place c h (opposite s v) := by
  by_cases core : Pure y ∧ Pure x
  · exact Or.inl core
  right
  have hsome : ∃ h, Private (triple r h y) ∨ Private (triple c h x) := by
    by_cases h : Pure y
    · obtain ⟨g,hg⟩ := find_private c x (fun h' => core ⟨h,h'⟩)
      exact ⟨g,Or.inr hg⟩
    · obtain ⟨g,hg⟩ := find_private r y h
      exact ⟨g,Or.inl hg⟩
  obtain ⟨h, hp⟩ := hsome
  obtain ⟨h₁,h₂,hd⟩ := ha h
  have hY : triple r h y ≠ 0 :=
    hp.elim private_ne (fun ht => confined_ne r h hy (h₂ ht))
  have hX : triple c h x ≠ 0 :=
    hp.elim (fun ht => confined_ne c h hx (h₁ ht)) private_ne
  have hn : differences (triple r h y) ≠ 0 := by
    intro e
    apply hY
    rw [← path_inverse (triple r h y), e]
    simp [path]
  have hm : differences (backwards (triple c h x)) ≠ 0 := by
    intro e
    apply hX
    rw [← reverse_inverse (triple c h x), e]
    simp [reversePath]
  obtain ⟨s,u,v,he,hf⟩ := six_directions _ _ hn hm (differences_sum _) (differences_sum _) hd
  have ey := congrArg path he
  have ex := congrArg reversePath hf
  rw [path_inverse] at ey
  rw [reverse_inverse] at ex
  cases s with
  | none =>
    rw [(core_coords u).1] at ey
    rw [(core_coords v).2] at ex
    simp [ey,ex,Private] at hp
  | some s =>
    change triple r h y = direction s u at ey
    change triple c h x = opposite s v at ex
    have hu : u ≠ 0 := by
      intro hz
      apply hY
      rw [ey,hz]
      simp [direction, path, edge]
    have hv : v ≠ 0 := by
      intro hz
      apply hX
      rw [ex,hz]
      simp [opposite, reversePath, edge]
    have hpy : Private (triple r h y) := ey.symm ▸ direction_private s hu
    have hpx : Private (triple c h x) := ex.symm ▸ opposite_private s hv
    exact ⟨h,s,u,v,(h₂ hpx).trans (congrArg (place r h) ey),
      (h₁ hpy).trans (congrArg (place c h) ex)⟩

lemma placed (r : H → R) (h : H) (z : Fin 3 → V) :
    triple r h (place r h z) = z := by
  funext i
  fin_cases i <;> simp [triple,place]

lemma other {g h : H} (hne : g ≠ h) (r : H → R) (z : Fin 3 → V) :
    ¬ Private (triple r g (place r h z)) := by
  simp [Private,triple,place,hne]

lemma disjoint_core (x : Fin 3 → V) (y : Fin 3 → W) (hx : ¬ Private x) (hy : ¬ Private y) :
    ∀ i, differences x i = 0 ∨ differences (backwards y) i = 0 := by
  simp [Private] at hx hy
  intro i
  fin_cases i <;> simp [differences,backwards,hx.1,hx.2,hy.1,hy.2]

lemma opposite_disjoint (s : Fin 5) (u : V) (v : W) :
    ∀ i, differences (direction s u) i = 0 ∨ differences (backwards (opposite s v)) i = 0 := by
  intro i
  fin_cases s <;> fin_cases i <;>
    simp [direction,opposite,edge,leftPair,rightPair,differences,backwards,path,reversePath]

theorem place_allowed (r : H → R) (c : H → C) (h : H) (s : Fin 5) (u : V) (v : W) :
    Allowed r c (place r h (direction s u)) (place c h (opposite s v)) := by
  intro g
  by_cases hgh : g = h
  · subst g
    rw [placed,placed]
    exact ⟨fun _ => rfl, fun _ => rfl, opposite_disjoint _ _ _⟩
  · have h₁ := other hgh r (direction s u)
    have h₂ := other hgh c (opposite s v)
    exact ⟨fun e => (h₁ e).elim, fun e => (h₂ e).elim, disjoint_core _ _ h₁ h₂⟩

theorem pure_allowed (r : H → R) (c : H → C) {y : Side R H V} {x : Side C H W}
    (hy : Pure y) (hx : Pure x) : Allowed r c y x := by
  intro h
  have h₁ : ¬ Private (triple r h y) := by simp [Private,triple,hy _ _]
  have h₂ : ¬ Private (triple c h x) := by simp [Private,triple,hx _ _]
  exact ⟨fun e => (h₁ e).elim, fun e => (h₂ e).elim, disjoint_core _ _ h₁ h₂⟩

lemma place_marker (p : H → R × C) (h : H) (s : Fin 5) (u : V) :
    place (fun h => (p h).1) h (direction s u) = marker p h s u := by
  funext i
  rcases i with i | ⟨g,j⟩ <;> rfl

end Classification

section MarkerRows

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- A nonzero entry of the marker row restricts the output to its line. -/
def Uses (p : H → R × C) (y : Side R H V) (w : H → Fin 5 → W) : Prop :=
  ∀ h s, w h s ≠ 0 → ∃ u, y = marker p h s u

def Single (w : H → Fin 5 → W) (h : H) (s : Fin 5) : Prop :=
  ∀ g t, w g t ≠ 0 → h = g ∧ s = t

lemma one_marker (p : H → R × C) {y : Side R H V} {w : H → Fin 5 → W}
    (hy : y ≠ 0) (hw : Uses p y w) (h : H) (s : Fin 5) (u : V)
    (he : y = marker p h s u) : Single w h s := by
  intro g t hgt
  obtain ⟨v,hv⟩ := hw g t hgt
  exact marker_unique p (he ▸ hy) (he.symm.trans hv)

lemma no_core_marker (p : H → R × C) {y : Side R H V} {w : H → Fin 5 → W}
    (hy : y ≠ 0) (hw : Uses p y w) (hc : Pure y) : w = 0 := by
  funext h s
  by_contra hn
  obtain ⟨u,he⟩ := hw h s hn
  have hn' : u ≠ 0 := fun hu => hy (he.trans (hu ▸ marker_zero p h s))
  obtain ⟨i,hi⟩ := marker_private p h s hn'
  rw [← he] at hi
  exact hi (hc _ _)

/-- The possible types of any nonzero term, including terms whose
entire row is supported on the markers. -/
theorem classify_term (p : H → R × C) {y : Side R H V} {x : Side C H W}
    {w : H → Fin 5 → W} (hy : y ≠ 0) (hn : x ≠ 0 ∨ w ≠ 0)
    (ha : Allowed (fun h => (p h).1) (fun h => (p h).2) y x)
    (hw : Uses p y w) :
    (Pure y ∧ Pure x ∧ w = 0) ∨ ∃ (h : H) (s : Fin 5) (u : V) (v : W),
      y = marker p h s u ∧ x = place (fun g => (p g).2) h (opposite s v) ∧
      Single w h s := by
  by_cases hx : x = 0
  · obtain ⟨h,hh⟩ := Function.ne_iff.mp (hn.resolve_left (not_not.mpr hx))
    obtain ⟨s,hs⟩ := Function.ne_iff.mp hh
    obtain ⟨u,hu⟩ := hw h s hs
    refine Or.inr ⟨h,s,u,0,hu,?_,one_marker p hy hw h s u hu⟩
    have hz : opposite s (0 : W) = 0 := by simp [opposite, reversePath, edge]
    rw [hx,hz]
    funext i
    rcases i with i | ⟨g,i⟩ <;> simp [place]
  rcases classify _ _ hy hx ha with ⟨h₁,h₂⟩ | ⟨h,s,u,v,hu,hv⟩
  · exact Or.inl ⟨h₁,h₂,no_core_marker p hy hw h₁⟩
  · have he := hu.trans (place_marker p h s u)
    exact Or.inr ⟨h,s,u,v,he,hv,one_marker p hy hw h s u he⟩

theorem marked_allowed (p : H → R × C) (h : H) (s : Fin 5) (u : V) (v : W)
    {w : H → Fin 5 → W} (hw : Single w h s) :
    Allowed (fun g => (p g).1) (fun g => (p g).2) (marker p h s u)
      (place (fun g => (p g).2) h (opposite s v)) ∧ Uses p (marker p h s u) w := by
  constructor
  · rw [← place_marker]
    exact place_allowed _ _ h s u v
  · intro g t hgt
    obtain ⟨rfl,rfl⟩ := hw g t hgt
    exact ⟨u,rfl⟩

end MarkerRows

/-- The five directional coefficients give a three by three array of blocks. -/
def tile (B : Fin 5 → Block N K) (i j : Fin 3) : Block N K :=
  ∑ s, (outEdge K s i * rowEdge K s j) • B s

def signed (X : Block N K) : Fin 5 → Block N K := ![-X,X,X,-X,X]

/-- The signed five directions cancel an arbitrary block at the core
position and leave every private position zero. -/
theorem cancel (X : Block N K) (i j : Fin 3) :
    tile (signed X) i j = if i = 0 ∧ j = 0 then -X else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [tile, signed, outEdge, rowEdge, Fin.sum_univ_succ]

/-- In the other direction the private zero conditions force all five
coefficients, even over a field of characteristic two. -/
theorem forced (B : Fin 5 → Block N K)
    (h : ∀ i j, ¬ (i = 0 ∧ j = 0) → tile B i j = 0) :
    B = signed (-(tile B 0 0)) := by
  have h₁ := h 0 1 (by decide)
  have h₂ := h 1 0 (by decide)
  have h₃ := h 1 2 (by decide)
  have h₄ := h 2 2 (by decide)
  simp [tile, outEdge, rowEdge, Fin.sum_univ_succ] at h₁ h₂ h₃ h₄
  have b₁ := eq_neg_of_add_eq_zero_right h₁
  have b₂ := eq_neg_of_add_eq_zero_right h₂
  have b₃ := eq_neg_of_add_eq_zero_right h₃
  have b₄ := eq_neg_of_add_eq_zero_right h₄
  funext i
  fin_cases i <;> simp [signed, tile, outEdge, rowEdge, Fin.sum_univ_succ, b₄, b₃, b₂, b₁]

/-- Entrywise multiplication of the two coordinate vectors gives the
same block as the scalar directional pattern times the outer product. -/
lemma term_block (s : Fin 5) (u v : N → K) (i j : Fin 3) (a b : N) :
    direction s u i a * opposite s v j b =
      ((outEdge K s i * rowEdge K s j) • Matrix.vecMulVec u v) a b := by
  unfold opposite
  rw [output_coords (K := K), row_coords (K := K)]
  simp [Pi.smul_apply, smul_eq_mul, Matrix.vecMulVec, mul_left_comm, mul_assoc, mul_comm]

/-- Products really are the sums of the contributions in the specified
direction, with the same output used on the marker and its opposite row. -/
lemma sum_group {n : ℕ} (s : Fin 5) (U : Matrix N (Fin n) K)
    (V : Matrix (Fin n) N K) (i j : Fin 3) (a b : N) :
    (∑ l, direction s (U.col l) i a * opposite s (V.row l) j b) =
      ((outEdge K s i * rowEdge K s j) • (U * V)) a b := by
  simp_rw [term_block]
  simp [Matrix.vecMulVec, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]

/-- The same columns of U realize the prescribed output on a marker. -/
lemma sum_marker {n : ℕ} [DecidableEq N] (s : Fin 5) (U : Matrix N (Fin n) K)
    (W : Matrix (Fin n) N K) (hw : U * W = 1) (i : Fin 3) (a b : N) :
    (∑ l, direction s (U.col l) i a * W l b) =
      outEdge K s i * (1 : Block N K) a b := by
  rw [← hw]
  simp [output_coords (K := K), smul_eq_mul, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

/-- Equality to the prescribed marker is equivalent to the identity
factorization. It suffices to inspect one private coordinate of the line. -/
lemma marker_iff {n : ℕ} [DecidableEq N] (s : Fin 5) (U : Matrix N (Fin n) K)
    (W : Matrix (Fin n) N K) :
    U * W = 1 ↔ ∀ (i : Fin 3) (a b : N),
      (∑ l, direction s (U.col l) i a * W l b) =
        outEdge K s i * (1 : Block N K) a b := by
  refine ⟨fun hw => sum_marker s U W hw, ?_⟩
  intro h
  have he : ∃ i : Fin 2, outEdge K s i.succ = 1 := by
    fin_cases s
    · exact ⟨0,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  obtain ⟨i,hi⟩ := he
  ext a b
  simpa [output_coords (K := K), hi, Matrix.mul_apply] using h i.succ a b

/-- Summing over the five lines recovers the unmarked block, before
one sums over the holes. The number of terms can depend on the line. -/
lemma sum_tile (n : Fin 5 → ℕ) (U : (s : Fin 5) → Matrix N (Fin (n s)) K)
    (V : (s : Fin 5) → Matrix (Fin (n s)) N K) (i j : Fin 3) (a b : N) :
    (∑ s, ∑ l, direction s ((U s).col l) i a * opposite s ((V s).row l) j b) =
      tile (fun s => U s * V s) i j a b := by
  simp_rw [sum_group]
  simp [tile, Matrix.sum_apply]

/-- A factorization through n coordinates is a sum of n outer products. -/
def Factors (A : Matrix R C K) (n : ℕ) : Prop :=
  ∃ (U : Matrix R (Fin n) K) (V : Matrix (Fin n) C K), U * V = A

lemma rank_lower [Fintype C] (A : Matrix R C K) {n : ℕ} (h : Factors A n) :
    A.rank ≤ n := by
  obtain ⟨U,V,rfl⟩ := h
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_card_width U)

lemma at_rank [Fintype R] [Fintype C] (A : Matrix R C K) : Factors A A.rank := by
  let W := Submodule.span K (Set.range A.col)
  let b := finBasis K W
  let col (j : C) : W := ⟨A.col j, Submodule.subset_span ⟨j,rfl⟩⟩
  rw [Matrix.rank_eq_finrank_span_cols]
  refine ⟨Matrix.of fun i l => (b l).val i, Matrix.of fun l j => b.equivFun (col j) l, ?_⟩
  ext i j
  have he := congrArg (fun v : W => v.val i) (b.sum_equivFun (col j))
  simpa only [Matrix.mul_apply, Matrix.of_apply, Submodule.coe_sum, Finset.sum_apply,
    Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mul_comm, col, Matrix.col_apply]
    using he

variable [Fintype N] [DecidableEq N]

/-- Each term in one marker group has a single output column. Its two
row parts supply the unmarked direction and the marker respectively. -/
def Marked (B : Block N K) (n : ℕ) : Prop :=
  ∃ (U : Matrix N (Fin n) K) (V W : Matrix (Fin n) N K), U * V = B ∧ U * W = 1

lemma marker_lower (B : Block N K) {n : ℕ} (h : Marked B n) : Fintype.card N ≤ n := by
  obtain ⟨U,_,W,_,hw⟩ := h
  simpa only [Matrix.rank_one] using rank_lower (1 : Block N K) (n := n) ⟨U,W,hw⟩

lemma marker_upper (B : Block N K) : Marked B (Fintype.card N) := by
  let e := Fintype.equivFin N
  let U := Matrix.of fun i j => if e i = j then (1 : K) else 0
  let pull (M : Block N K) := Matrix.of fun i j => M (e.symm i) j
  have h (M : Block N K) : U * pull M = M := by
    ext i j
    simp [U, pull, Matrix.mul_apply]
  exact ⟨U, pull B, pull 1, h _, h _⟩

/-- The underlying block matrix, with no extra rows or columns. -/
abbrev Core (R C N K : Type*) := Matrix (R × N) (C × N) K

def entry (A : Core R C N K) (r : R) (c : C) : Block N K :=
  A.submatrix (fun i => (r,i)) (fun j => (c,j))

/-- The map p lists the positions of the independent holes. No equality
is required between two holes that share a row or a column. -/
def Completes (p : H → R × C) (M A : Core R C N K) : Prop :=
  ∀ r c, (r,c) ∉ Set.range p → entry A r c = entry M r c

variable [Fintype H]

/-- After grouping the terms by hole and direction, all private entries
vanish and the contributions in the common block add to the given target. -/
def Assembles (p : H → R × C) (M A : Core R C N K)
    (B : H → Fin 5 → Block N K) : Prop :=
  (∀ h i j, ¬ (i = 0 ∧ j = 0) → tile (B h) i j = 0) ∧
  ∀ r c, entry A r c + (∑ h, if p h = (r,c) then tile (B h) 0 0 else 0) = entry M r c

/-- Extend the core matrix by zero on the private coordinates. -/
def extend (A : Core R C N K) :
    (R ⊕ (H × Fin 2)) → (C ⊕ (H × Fin 2)) → Block N K
  | .inl r, .inl c => entry A r c
  | _, _ => 0

/-- Place the three by three block array of a single hole in the full
unmarked matrix. Only its corner can meet another hole's array. -/
def patch (p : H → R × C) (h : H) (B : Fin 5 → Block N K) :
    (R ⊕ (H × Fin 2)) → (C ⊕ (H × Fin 2)) → Block N K
  | .inl r, .inl c => if p h = (r,c) then tile B 0 0 else 0
  | .inl r, .inr (g,j) => if g = h then
      (if r = (p h).1 then tile B 0 j.succ else 0) else 0
  | .inr (g,i), .inl c => if g = h then
      (if c = (p h).2 then tile B i.succ 0 else 0) else 0
  | .inr (g,i), .inr (k,j) => if g = h then
      (if k = h then tile B i.succ j.succ else 0) else 0

omit [Fintype N] [DecidableEq N] in
/-- Equivalence with the full unmarked block equality, including holes
in the same row or column. -/
theorem assembly_iff (p : H → R × C) (M A : Core R C N K)
    (B : H → Fin 5 → Block N K) :
    Assembles p M A B ↔ ∀ i j, extend A i j + (∑ h, patch p h (B h) i j) = extend M i j := by
  constructor
  · rintro ⟨hz,he⟩ (r | ⟨g,i⟩) (c | ⟨k,j⟩)
    · exact he r c
    · simp [extend,patch,hz]
    · simp [extend,patch,hz]
    · simp [extend,patch,hz]
  · intro ha
    refine ⟨?_,fun r c => ha (.inl r) (.inl c)⟩
    intro h i j hn
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hn ⟨rfl,rfl⟩).elim
      | succ j => simpa [extend,patch] using ha (.inl (p h).1) (.inr (h,j))
    | succ i =>
      cases j using Fin.cases with
      | zero => simpa [extend,patch] using ha (.inr (h,i)) (.inl (p h).2)
      | succ j => simpa [extend,patch] using ha (.inr (h,i)) (.inr (h,j))

omit [Fintype N] [DecidableEq N] in
lemma extract {p : H → R × C} {M A : Core R C N K} {B : H → Fin 5 → Block N K}
    (h : Assembles p M A B) : Completes p M A := by
  intro r c hrc
  have hz (i : H) : p i ≠ (r,c) := fun he => hrc ⟨i,he⟩
  simpa [hz] using h.2 r c

def fill (p : H → R × C) (M A : Core R C N K) (h : H) : Fin 5 → Block N K :=
  signed (entry A (p h).1 (p h).2 - entry M (p h).1 (p h).2)

omit [Fintype N] [DecidableEq N] in
lemma insert_holes {p : H → R × C} (hp : Function.Injective p)
    {M A : Core R C N K} (hc : Completes p M A) : Assembles p M A (fill p M A) := by
  refine ⟨fun h i j hne => by simp [fill, cancel, hne], ?_⟩
  intro r c
  by_cases hrc : (r,c) ∈ Set.range p
  · obtain ⟨h,he⟩ := hrc
    rw [Finset.sum_eq_single h]
    · simp [he, fill, cancel]
    · intro i _ hi
      exact if_neg (fun e => hi (hp (e.trans he.symm)))
    · simp
  · have hz (i : H) : p i ≠ (r,c) := fun he => hrc ⟨i,he⟩
    simp [hz, hc r c hrc]

variable [Fintype C]

/-- The set of lengths of grouped decompositions. Each factorization
of a group uses the same output vectors for its two row parts. -/
def lengths (p : H → R × C) (M : Core R C N K) : Set ℕ :=
  {m | ∃ (A : Core R C N K) (B : H → Fin 5 → Block N K) (c : ℕ)
    (n : H → Fin 5 → ℕ), Assembles p M A B ∧ Factors A c ∧
    (∀ h s, Marked (B h s) (n h s)) ∧ m = (∑ h, ∑ s, n h s) + c}

def ranks (p : H → R × C) (M : Core R C N K) : Set ℕ :=
  {m | ∃ A, Completes p M A ∧ A.rank = m}

theorem lower {p : H → R × C} {M : Core R C N K} {m : ℕ} (h : m ∈ lengths p M) :
    ∃ r ∈ ranks p M, 5 * Fintype.card H * Fintype.card N + r ≤ m := by
  obtain ⟨A,B,c,n,ha,hc,hn,rfl⟩ := h
  refine ⟨A.rank, ⟨A, extract ha, rfl⟩, Nat.add_le_add ?_ (rank_lower _ hc)⟩
  have ht : (∑ _h : H, ∑ _s : Fin 5, Fintype.card N) ≤ ∑ h, ∑ s, n h s :=
    Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun s _ => marker_lower _ (hn h s)
  simpa [mul_assoc, mul_left_comm, mul_comm] using ht

theorem upper [Fintype R] {p : H → R × C} (hp : Function.Injective p)
    {M : Core R C N K} {r : ℕ} (hr : r ∈ ranks p M) :
    5 * Fintype.card H * Fintype.card N + r ∈ lengths p M := by
  obtain ⟨A,hc,rfl⟩ := hr
  exact ⟨A,fill p M A,A.rank,fun _ _ => Fintype.card N,insert_holes hp hc,at_rank A,
    fun _ _ => marker_upper _, by simp [mul_left_comm, mul_comm]⟩

/-- The exact cost once the separated prohibitions have been used to
sort the terms. There is no restriction on the incidence of the holes. -/
theorem grouped_minimum [Fintype R] {p : H → R × C} (hp : Function.Injective p)
    {M : Core R C N K} {r : ℕ} (hr : IsLeast (ranks p M) r) :
    IsLeast (lengths p M) (5 * Fintype.card H * Fintype.card N + r) := by
  refine ⟨upper hp hr.1, ?_⟩
  intro m hm
  obtain ⟨t,ht,hb⟩ := lower hm
  exact (Nat.add_le_add_left (hr.2 ht) _).trans hb

/-- The scalar target at block size N. At the holes its initial values
may be set to zero. They do not affect the minimum. -/
def lift (N : Type*) [DecidableEq N] (M : Matrix R C K) : Core R C N K :=
  Matrix.of fun i j => if i.2 = j.2 then M i.1 j.1 else 0

/-- For every field and block size, the least grouped length is the least
completion rank plus exactly five times the number of holes times the block size. -/
theorem profile [Fintype R] {p : H → R × C} (hp : Function.Injective p)
    (M : Matrix R C K) :
    IsLeast (lengths p (lift N M))
      (5 * Fintype.card H * Fintype.card N + sInf (ranks p (lift N M))) := by
  have h : (ranks p (lift N M)).Nonempty :=
    ⟨_, lift N M, fun _ _ _ => rfl, rfl⟩
  exact grouped_minimum hp ⟨Nat.sInf_mem h, fun _ hr => Nat.sInf_le hr⟩

end
end SixDirections
