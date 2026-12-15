import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Reconstructing a finite ring from triples

The extension principle is proved for an abstract family of row subgroups.
The hypotheses record only incidence, connectedness and additive relations.
In particular the target need not commute. The application to binary residue
spaces below checks the geometry as well. The remaining sections concern the
rank-two coefficient and the change of addition.
-/

namespace Changes14

section Extension

variable {A H I : Type*} [AddCommGroup A] [Group H]

/-- The shift h can be applied at y through primitive points. -/
def Eligible (P : A → Prop) (h y : A) : Prop := P y ∧ P (y + h)

/-- Adjacency both before and after a shift. -/
def Edge (B : A → A → Prop) (h y z : A) : Prop :=
  B y z ∧ B (y + h) (z + h)

/-- A list of primitive-preserving shifts, read from right to left. -/
def Walk (P : A → Prop) (z : A) : List A → Prop
  | [] => P z
  | h :: l => P ((z + l.sum) + h) ∧ Walk P z l

theorem Walk.finish {P : A → Prop} {z : A} {l : List A} (h : Walk P z l) :
    P (z + l.sum) := by
  cases l with
  | nil => simpa [Walk] using h
  | cons x xs =>
    have h' := h.1
    rwa [List.sum_cons, add_comm x, ← add_assoc]

def Letters (L : I → A → Prop) (xs : List A) : Prop :=
  ∀ x ∈ xs, ∃ i, L i x

/-- A row relation of length at least two has another term that can be
added to the first in one row subgroup. For matrix rows, look at a nonzero
entry of the first term after reduction, or use that the kernel is common. -/
def Reducible (L : I → A → Prop) : Prop :=
  ∀ x xs, xs ≠ [] → Letters L (x :: xs) → x + xs.sum = 0 →
    ∃ y ∈ xs, ∃ i, L i x ∧ L i y

structure Geometry (P : A → Prop) (B : A → A → Prop) (L : I → A → Prop) : Prop where
  pair : ∀ x y, B x y → P x ∧ P y ∧ P (x+y)
  shear : ∀ x y, B x y → B x (y-x)
  diff : ∀ x, ∃ y, Eligible P x y
  connect : ∀ i h, L i h → ∀ y z, Eligible P h y → Eligible P h z →
    Relation.ReflTransGen (Edge B h) y z
  zero : ∀ i, L i 0
  add : ∀ i x y, L i x → L i y → L i (x+y)
  triple : ∀ i x y, L i x → L i y →
    ∃ z, P z ∧ P (z+y) ∧ P ((z+y)+x)
  square : ∀ i j x y, i ≠ j → L i x → L j y →
    ∃ z, P z ∧ P (z+y) ∧ P (z+x) ∧ P ((z+y)+x)
  reduce : Reducible L
  span : ∀ x, ∃ xs, Letters L xs ∧ xs.sum = x
  shift : ∀ x, P x → ∃ z xs, B x z ∧ Letters L xs ∧ xs.sum = x ∧ Walk P z xs

variable {P : A → Prop} {B : A → A → Prop} {L : I → A → Prop}

theorem edge_difference {f : A → H}
    (hf : ∀ x y, B x y → f (x+y) = f x * f y)
    (shear : ∀ x y, B x y → B x (y-x))
    {h y z : A} (e : Edge B h y z) :
    f (y+h) * (f y)⁻¹ = f (z+h) * (f z)⁻¹ := by
  have a := hf y (z-y) (shear y z e.1)
  have b := hf (y+h) (z+h-(y+h)) (shear _ _ e.2)
  rw [add_sub_cancel] at a b
  rw [add_sub_add_right_eq_sub] at b
  rw [a, b, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]

/-- Equalities of increments propagate along the translated graph. -/
theorem increments (geo : Geometry P B L) {f : A → H}
    (hf : ∀ x y, B x y → f (x+y) = f x * f y) :
    ∃ D : A → H, ∀ i h, L i h → ∀ y, Eligible P h y → f (y+h) = D h * f y := by
  choose base hb using geo.diff
  refine ⟨fun h => f (base h+h) * (f (base h))⁻¹, ?_⟩
  intro i h hi y hy
  have eq : f (y+h) * (f y)⁻¹ = f (base h+h) * (f (base h))⁻¹ := by
    have aux : ∀ z, Relation.ReflTransGen (Edge B h) y z →
        f (y+h) * (f y)⁻¹ = f (z+h) * (f z)⁻¹ := by
      intro z hz
      induction hz with
      | refl => rfl
      | tail _ e ih => exact ih.trans (edge_difference hf geo.shear e)
    exact aux _ (geo.connect i h hi y (base h) hy (hb h))
  dsimp only
  rw [← eq, inv_mul_cancel_right]

/-- A triangle proves multiplicativity in a single row, a square gives
commutation between rows. -/
theorem row_laws (geo : Geometry P B L) {f D : A → H}
    (step : ∀ i h, L i h → ∀ y, Eligible P h y → f (y+h) = D h * f y) :
    (∀ i x y, L i x → L i y → D (x+y) = D x * D y) ∧
      (∀ i j x y, L i x → L j y → Commute (D x) (D y)) := by
  have row : ∀ i x y, L i x → L i y → D (x+y) = D x * D y := by
    intro i x y hx hy
    obtain ⟨z, hz, hzy, hzyx⟩ := geo.triple i x y hx hy
    apply mul_right_cancel (b := f z)
    have hsum : z + (x+y) = z+y+x := by abel
    rw [← step i _ (geo.add i x y hx hy) z ⟨hz, hsum.symm ▸ hzyx⟩,
      hsum, step i x hx (z+y) ⟨hzy, hzyx⟩, step i y hy z ⟨hz, hzy⟩, mul_assoc]
  refine ⟨row, ?_⟩
  intro i j x y hx hy
  change D x * D y = D y * D x
  by_cases eq : i = j
  · subst j
    rw [← row i x y hx hy, ← row i y x hy hx, add_comm]
  obtain ⟨z, hz, hzy, hzx, hzyx⟩ := geo.square i j x y eq hx hy
  have hsum : z+x+y = z+y+x := by abel
  apply mul_right_cancel (b := f z)
  rw [mul_assoc, mul_assoc, ← step j y hy z ⟨hz, hzy⟩,
    ← step i x hx z ⟨hz, hzx⟩, ← step i x hx (z+y) ⟨hzy, hzyx⟩,
    ← step j y hy (z+x) ⟨hzx, hsum.symm ▸ hzyx⟩, hsum]

theorem zero_word (geo : Geometry P B L) {D : A → H}
    (row : ∀ i x y, L i x → L i y → D (x+y) = D x * D y)
    (comm : ∀ i j x y, L i x → L j y → Commute (D x) (D y))
    (xs : List A) (letters : Letters L xs) (total : xs.sum = 0) :
    (xs.map D).prod = 1 := by
  induction xs using (measure List.length).wf.induction with
  | h xs ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [List.sum_cons] at total
      by_cases e : xs = []
      · subst xs
        obtain ⟨i, _⟩ := letters x (by simp)
        have h0 := row i 0 0 (geo.zero i) (geo.zero i)
        rw [zero_add] at h0
        have hd : D 0 = 1 := mul_left_cancel (h0.symm.trans (mul_one (D 0)).symm)
        simp only [List.sum_nil, add_zero] at total
        simp [total, hd]
      obtain ⟨y, hy, i, hx, hyi⟩ := geo.reduce x xs e letters total
      obtain ⟨l,r,rfl⟩ := List.append_of_mem hy
      have ct : Commute (D y) (l.map D).prod := by
        apply Commute.list_prod_right
        intro v hv
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
        obtain ⟨j,hj⟩ := letters z (by simp [hz])
        exact comm i j y z hyi hj
      have hs : ((x+y) :: (l++r)).sum = 0 := by
        rw [List.sum_append, List.sum_cons] at total
        rw [List.sum_cons, List.sum_append]
        convert total using 1
        abel
      have hl : Letters L ((x+y) :: (l++r)) := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨i, geo.add i x y hx hyi⟩
        rcases List.mem_append.mp hv with h | h <;> exact letters v (by simp [h])
      have result := ih ((x+y) :: (l++r)) (by change ((x+y) :: (l++r)).length < (x :: (l ++ y :: r)).length; simp) hl hs
      simp only [List.map_cons, List.map_append, List.prod_cons, List.prod_append,
        row i x y hx hyi] at result ⊢
      rw [← mul_assoc (l.map D).prod, ← ct.eq, mul_assoc (D y), ← mul_assoc]
      exact result

theorem extension (geo : Geometry P B L) {f : A → H}
    (hf : ∀ x y, B x y → f (x+y) = f x * f y) :
    ∃! F : A → H,
      (∀ x y, F (x+y) = F x * F y) ∧ (∀ x, P x → F x = f x) := by
  obtain ⟨D, step⟩ := increments geo hf
  obtain ⟨row, comm⟩ := row_laws geo step
  choose word hw hs using geo.span
  let F : A → H := fun x => ((word x).map D).prod
  have evaluate : ∀ l, Letters L l → F l.sum = (l.map D).prod := by
    intro l hl
    apply mul_right_cancel (b := F (-l.sum))
    have first := zero_word geo row comm (word l.sum ++ word (-l.sum))
      (List.forall_mem_append.mpr ⟨hw _, hw _⟩) (by simp [hs])
    have second := zero_word geo row comm (l ++ word (-l.sum))
      (List.forall_mem_append.mpr ⟨hl, hw _⟩) (by simp [hs])
    rw [List.map_append, List.prod_append] at first second
    exact first.trans second.symm
  have mult : ∀ x y, F (x+y) = F x * F y := by
    intro x y
    have e := evaluate (word x ++ word y) (List.forall_mem_append.mpr ⟨hw _, hw _⟩)
    rw [List.sum_append, hs, hs, List.map_append, List.prod_append] at e
    exact e
  have travel : ∀ z l, Letters L l → Walk P z l → f (z+l.sum) = (l.map D).prod * f z := by
    intro z l
    induction l with
    | nil => simp
    | cons h l ih =>
      intro hl w
      obtain ⟨i, hi⟩ := hl h (by simp)
      have wt : Walk P z l := w.2
      have ht : Letters L l := fun x hx => hl x (List.mem_cons_of_mem _ hx)
      rw [List.sum_cons, add_comm h, ← add_assoc,
        step i h hi (z+l.sum) ⟨wt.finish, w.1⟩, ih ht wt,
        List.map_cons, List.prod_cons, mul_assoc]
  have agree : ∀ x, P x → F x = f x := by
    intro x hx
    obtain ⟨z, l, bxz, hl, eq, w⟩ := geo.shift x hx
    have e := travel z l hl w
    rw [← evaluate l hl, eq, add_comm, hf x z bxz] at e
    exact mul_right_cancel e.symm
  refine ⟨F, ⟨mult, agree⟩, ?_⟩
  rintro G ⟨gm, ge⟩
  funext x
  obtain ⟨y, hy, hyx⟩ := geo.diff x
  have e := (ge _ hyx).trans (agree _ hyx).symm
  rw [gm, mult, ge _ hy, agree _ hy] at e
  exact mul_left_cancel e

theorem injective_extension (geo : Geometry P B L) {F : A → H}
    (mult : ∀ x y, F (x+y) = F x * F y)
    (inj : ∀ x y, P x → P y → F x = F y → x = y) : Function.Injective F := by
  intro x y he
  obtain ⟨z, hz, hzs⟩ := geo.diff (x-y)
  have tr : F (z+(x-y)) = F z := by
    apply mul_right_cancel (b := F y)
    rw [← mult, add_assoc, sub_add_cancel, mult, he]
  have e := inj _ _ hzs hz tr
  exact sub_eq_zero.mp (add_left_cancel (e.trans (add_zero z).symm))

/-- If each primitive triple moves by one additive map commuting with a
family of scalars, the point map extends uniquely and commutes with all of
them. Taking the scalar family to be left multiplication proves the primitive
part of the individual-orbit assertion in Corollary 5.1. -/
theorem linear_of_triples {K : Type*} (geo : Geometry P B L)
    (s : K → A →+ A) (f : A → A)
    (orbit : ∀ x y z, P x → P y → P z →
      ∃ g : A →+ A, (∀ r a, g (s r a) = s r (g a)) ∧
        g x = f x ∧ g y = f y ∧ g z = f z) :
    ∃! F : A → A, (∀ a b, F (a+b) = F a + F b) ∧
      (∀ x, P x → F x = f x) ∧ ∀ r a, F (s r a) = s r (F a) := by
  let m : A → Multiplicative A := fun a => Multiplicative.ofAdd (f a)
  have step : ∀ x y, B x y → m (x+y) = m x * m y := by
    intro x y h
    obtain ⟨hx, hy, hxy⟩ := geo.pair x y h
    obtain ⟨g, _, gx, gy, gxy⟩ := orbit x y _ hx hy hxy
    change f (x+y) = f x + f y
    rw [← gxy, ← gx, ← gy, map_add]
  obtain ⟨M, ⟨ma, me⟩, unique⟩ := extension geo step
  let F : A → A := fun a => (M a).toAdd
  have add : ∀ a b, F (a+b) = F a + F b := ma
  have agrees : ∀ a, P a → F a = f a := me
  refine ⟨F, ⟨add, agrees, ?_⟩, ?_⟩
  · intro r a
    have primitive : ∀ x, P x → F (s r x) = s r (F x) := by
      intro x hx
      obtain ⟨y, hy, hys⟩ := geo.diff (s r x)
      obtain ⟨g, comm, gx, gy, gys⟩ := orbit x y _ hx hy hys
      rw [map_add, comm, gx, gy, ← agrees _ hys, add, agrees y hy] at gys
      rw [agrees x hx]
      exact (add_left_cancel gys).symm
    obtain ⟨x, hx, hxa⟩ := geo.diff a
    have e := primitive _ hxa
    rw [map_add, add, add, map_add, primitive x hx] at e
    exact add_left_cancel e
  · rintro G ⟨ga, ge, _⟩
    exact unique (fun a => Multiplicative.ofAdd (G a)) ⟨ga, ge⟩

end Extension

section Binary

variable {A K H : Type*} [AddCommGroup A] [AddCommGroup K] [Group H]

def Prim (q : A →+ K) (x : A) := q x ≠ 0

def BasisPair (q : A →+ K) (x y : A) := Prim q x ∧ Prim q y ∧ q x ≠ q y

/-- For a binary residue vector space there are at least three nonzero
residues. No dimension or finiteness assumption on the kernel is needed. -/
theorem binary_geometry (q : A →+ K) (surj : Function.Surjective q)
    (two : ∀ a : K, a+a = 0) (room : ∀ a b : K, ∃ c, c ≠ 0 ∧ c ≠ a ∧ c ≠ b) :
    Geometry (Prim q) (BasisPair q) (fun (_ : Unit) (_ : A) => True) := by
  have nz : ∀ x y, Prim q (x+y) ↔ q x ≠ q y := by
    intro x y
    unfold Prim
    rw [map_add, ← two (q y), ne_eq, add_left_inj]
  have avoid : ∀ x y, ∃ z, Prim q z ∧ Prim q (z+y) ∧ Prim q (z+y+x) := by
    intro x y
    obtain ⟨c, hc, hy, hxy⟩ := room (q y) (q (y+x))
    obtain ⟨z,rfl⟩ := surj c
    exact ⟨z, hc, (nz z y).mpr hy, by rw [add_assoc]; exact (nz _ _).mpr hxy⟩
  have edge : ∀ h y z, Eligible (Prim q) h y → Eligible (Prim q) h z → q y ≠ q z →
      Edge (BasisPair q) h y z := by
    intro h y z hy hz ne
    refine ⟨⟨hy.1,hz.1,ne⟩, hy.2, hz.2, ?_⟩
    simpa only [map_add, ne_eq, add_left_inj] using ne
  constructor
  · rintro x y ⟨hx, hy, ne⟩
    exact ⟨hx, hy, (nz _ _).mpr ne⟩
  · rintro x y ⟨hx, hy, ne⟩
    refine ⟨hx, ?_, ?_⟩
    · unfold Prim
      rw [map_sub, ne_eq, sub_eq_zero]
      exact Ne.symm ne
    · intro e
      rw [map_sub, eq_sub_iff_add_eq, two] at e
      exact hy e.symm
  · intro x
    obtain ⟨z,hz,hzx,_⟩ := avoid 0 x
    exact ⟨z,hz,hzx⟩
  · intro i h _ y z hy hz
    by_cases e : q y = q z
    · obtain ⟨c,hc,hch,hcy⟩ := room (q h) (q y)
      obtain ⟨t,rfl⟩ := surj c
      have ht : Eligible (Prim q) h t := ⟨hc, (nz _ _).mpr hch⟩
      exact (Relation.ReflTransGen.single (edge h y t hy ht hcy.symm)).tail
        (edge h t z ht hz (e ▸ hcy))
    exact Relation.ReflTransGen.single (edge h y z hy hz e)
  · intro; trivial
  · intros; trivial
  · intro _ x y _ _
    exact avoid x y
  · intro i j _ _ ne
    exact (ne (Subsingleton.elim i j)).elim
  · intro x xs ne _ _
    cases xs with
    | nil => exact (ne rfl).elim
    | cons y _ => exact ⟨y,by simp,(),trivial,trivial⟩
  · intro x
    exact ⟨[x], fun _ _ => ⟨(),trivial⟩, by simp⟩
  · intro x hx
    obtain ⟨c,hc,hcx,_⟩ := room (q x) 0
    obtain ⟨z,rfl⟩ := surj c
    refine ⟨z,[x],⟨hx,hc,hcx.symm⟩, fun _ _ => ⟨(),trivial⟩,by simp,?_⟩
    exact ⟨by simpa using (nz z x).mpr hcx, hc⟩

theorem binary_extension (q : A →+ K) (surj : Function.Surjective q)
    (two : ∀ a : K, a+a = 0) (room : ∀ a b : K, ∃ c, c ≠ 0 ∧ c ≠ a ∧ c ≠ b)
    (f : A → H) (hf : ∀ x y, BasisPair q x y → f (x+y) = f x * f y) :
    ∃! F : A → H, (∀ x y, F (x+y) = F x * F y) ∧ (∀ x, Prim q x → F x = f x) :=
  extension (binary_geometry q surj two room) hf

end Binary

section Stabilizer

/-- One relation of a row x is a column v with xv = 0. Write M r = vr,
choose a row w with a right inverse and require 1 + wv to be a unit.
The transformation a ↦ a + v(wa) detects the same relation for any row z
fixed by the stabilizer of x. The hypothesis on stabilizers uses the
rank-one transformations only. -/
theorem relation_of_stabilizer {C R : Type*} [AddCommGroup C] [Ring R]
    (x z w : C →+ R) (M : R →+ C)
    (xM : ∀ r, x (M r) = x (M 1) * r)
    (wM : ∀ r, w (M r) = w (M 1) * r)
    (right : ∃ b, w b = 1) (unit : IsUnit (1 + w (M 1)))
    (stable : let T := fun a => a + M (w a)
              Function.Bijective T → (∀ a, x (T a) = x a) → ∀ a, z (T a) = z a)
    (ker : x (M 1) = 0) : z (M 1) = 0 := by
  let T := fun a => a + M (w a)
  have cov : ∀ a, w (T a) = (1 + w (M 1)) * w a := by
    intro a
    dsimp only [T]
    rw [map_add, wM, add_mul, one_mul]
  have inj : Function.Injective T := by
    intro a b e
    have h := congrArg w e
    rw [cov, cov] at h
    have same := unit.mul_left_cancel h
    dsimp only [T] at e
    rw [same] at e
    exact add_right_cancel e
  have surj : Function.Surjective T := by
    intro b
    obtain ⟨r, hr⟩ : ∃ r, (1 + w (M 1)) * r = w b := by
      obtain ⟨u, hu⟩ := unit
      refine ⟨↑u⁻¹ * w b, ?_⟩
      rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
    refine ⟨b - M r, ?_⟩
    dsimp only [T]
    rw [map_sub, wM, ← hr, add_mul, one_mul, add_sub_cancel_right, sub_add_cancel]
  have fixed : ∀ a, x (T a) = x a := by
    intro a
    dsimp only [T]
    rw [map_add, xM, ker, zero_mul, add_zero]
  obtain ⟨b, hb⟩ := right
  have h : z (b + M (w b)) = z b := stable ⟨inj, surj⟩ fixed b
  rw [map_add, hb] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

end Stabilizer

section Coefficients

variable {R : Type*} [Ring R]

/-- The two outer coordinates of associativity on three basis vectors. -/
theorem three_coefficients {a b : R} (ha : IsUnit a) (hb : IsUnit b)
    (aa : a*a = a) (bb : b*b = b) : a = 1 ∧ b = 1 :=
  ⟨ha.mul_left_cancel (aa.trans (mul_one a).symm),
    hb.mul_left_cancel (bb.trans (mul_one b).symm)⟩

/-- One coordinate of associativity at (e₁,e₂,v e₁), for every unit v.
The coefficients need not commute. -/
theorem two_coefficients {a b : R} (ha : IsUnit a) (hb : IsUnit b)
    (assoc : ∀ v : R, IsUnit v → a*a + b*v = a+b*(b*v)) :
    ∃ u : R, a = 1+u ∧ b = 1+u ∧ u*u = 0 ∧ u+u = 0 ∧
      ∀ v : R, IsUnit v → u*(v-1) = 0 := by
  have e : ∀ v : R, IsUnit v → a*a-a = (b*b-b)*v := by
    intro v hv
    rw [sub_mul, mul_assoc, sub_eq_sub_iff_add_eq_add]
    exact (assoc v hv).trans (add_comm _ _)
  let u := a*a-a
  have eu : u = b*b-b := by simpa only [mul_one] using e 1 isUnit_one
  have kill : ∀ v : R, IsUnit v → u*(v-1) = 0 := by
    intro v hv
    rw [mul_sub, mul_one, eu, ← e v hv]
    exact sub_eq_zero.mpr eu
  have helper : ∀ c : R, IsUnit c → u = c*c-c → (c-1)*(c-1)=0 ∧ c=1+u := by
    intro c hc h
    have z : (c-1)*(c-1)=0 := by
      apply hc.mul_left_cancel
      rw [← mul_assoc, mul_sub c c, mul_one, ← h, kill c hc, mul_zero]
    refine ⟨z,?_⟩
    rw [h]
    calc
      c = c + (c-1)*(c-1) := by rw [z, add_zero]
      _ = 1 + (c*c-c) := by noncomm_ring
  obtain ⟨za, ea⟩ := helper a ha rfl
  obtain ⟨_,eb⟩ := helper b hb eu
  have z := kill (-1) isUnit_one.neg
  rw [mul_sub, mul_neg, mul_one, sub_eq_zero] at z
  have htwo : u+u=0 := by nth_rw 1 [← z]; exact neg_add_cancel _
  refine ⟨u, ea, eb, ?_, htwo, kill⟩
  rw [ea, add_sub_cancel_left] at za
  exact za

/-- An arbitrary symmetric biadditive correction with zero iterated products. -/
structure Correction (A : Type*) [AddCommGroup A] where
  err : A → A → A
  symm : ∀ x y, err x y = err y x
  linear : ∀ x y z, err (x+y) z = err x z + err y z
  nil : ∀ x y z, err (err x y) z = 0

namespace Correction
variable {A : Type*} [AddCommGroup A] (C : Correction A)

def op (x y : A) : A := x+y+C.err x y
def opposite (x : A) : A := -x+C.err x x

theorem right (x y z : A) : C.err x (y+z) = C.err x y + C.err x z := by
  rw [C.symm, C.linear, C.symm y, C.symm z]

theorem op_comm (x y : A) : C.op x y = C.op y x := by
  rw [op, op, C.symm, add_comm x y]

theorem op_assoc (x y z : A) : C.op (C.op x y) z = C.op x (C.op y z) := by
  simp only [op, C.linear, C.right, C.nil]
  rw [C.symm x (C.err y z), C.nil]
  abel

theorem err_zero (x : A) : C.err 0 x = 0 := by
  have h := C.linear 0 0 x
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem op_zero (x : A) : C.op 0 x = x := by
  rw [op, C.err_zero, zero_add, add_zero]

theorem op_inverse (x : A) : C.op (C.opposite x) x = 0 := by
  have h := C.linear (-x) x x
  rw [neg_add_cancel, C.err_zero] at h
  rw [op, opposite, C.linear, C.nil, add_zero]
  calc
    _ = C.err (-x) x + C.err x x := by abel
    _ = 0 := h.symm

end Correction
end Coefficients

section Twist

variable {R : Type*} [Ring R]

/-- These consequences of the binary support calculation suffice, even over
a noncommutative ring, for the scalar addition. -/
structure CentralTwist (u : R) : Prop where
  central : ∀ x, x*u = u*x
  nil : u*u = 0
  boolean : ∀ x, u*x*x = u*x

namespace CentralTwist

variable {u : R} (h : CentralTwist u)

include h

theorem twice : u+u=0 := by
  have e := h.boolean (-1)
  rw [mul_neg, mul_one, mul_neg, mul_one, neg_neg] at e
  nth_rw 1 [e]
  exact neg_add_cancel _

theorem symmetry (x y : R) : u*x*y = u*y*x := by
  have e := h.boolean (x+y)
  rw [mul_add u, add_mul, mul_add, mul_add, h.boolean, h.boolean] at e
  have hz : u*y*x+u*y*x=0 := by
    rw [← add_mul, ← add_mul, h.twice, zero_mul, zero_mul]
  calc
    u*x*y = (u*x + u*x*y + (u*y*x + u*y)) - (u*x+u*y) -
        (u*y*x+u*y*x) + u*y*x := by abel
    _ = u*y*x := by rw [e, hz, sub_self, sub_zero, zero_add]

theorem absorb (x y : R) : u*(u*x*y) = 0 := by
  rw [← mul_assoc, ← mul_assoc, h.nil, zero_mul, zero_mul]

/-- The sum r+s+urs is an abelian group law. -/
def correction : Correction R where
  err x y := u*x*y
  symm := h.symmetry
  linear := by intro x y z; rw [mul_add, add_mul]
  nil := by intro x y z; rw [h.absorb, zero_mul]

theorem contract (x y : R) : u*x*y*x = u*x*y := by
  rw [h.symmetry x y, ← h.central y, mul_assoc y u, mul_assoc y, h.boolean]

theorem left_distrib (x y z : R) :
    x * h.correction.op y z = h.correction.op (x*y) (x*z) := by
  change x*(y+z+u*y*z)=x*y+x*z+u*(x*y)*(x*z)
  rw [mul_add, mul_add, ← mul_assoc x, ← mul_assoc x, h.central,
    ← mul_assoc u x, ← mul_assoc (u*x*y), h.contract]

theorem right_distrib (x y z : R) :
    h.correction.op y z * x = h.correction.op (y*x) (z*x) := by
  change (y+z+u*y*z)*x=y*x+z*x+u*(y*x)*(z*x)
  rw [add_mul, add_mul, ← mul_assoc u y, ← h.central y,
    mul_assoc y u, mul_assoc y u, mul_assoc y (u*z), mul_assoc y (u*x),
    ← mul_assoc (u*x), h.contract, h.symmetry x z]

end CentralTwist
end Twist

section VectorCorrection

variable {A : Type*} [AddCommGroup A] (C : Correction A)

/-- Polarization of the rank-two coordinate change. -/
def shearPair (p : A × A) := (p.1 + C.err p.1 p.2, p.2 + C.err p.1 p.2)

def vectorError (p q : A × A) : A × A :=
  (C.err p.1 q.1 + C.err p.1 q.2 + C.err p.2 q.1,
   C.err p.2 q.2 + C.err p.1 q.2 + C.err p.2 q.1)

theorem nil_right (x y z : A) : C.err x (C.err y z) = 0 := by
  rw [C.symm, C.nil]

def vectorCorrection : Correction (A × A) where
  err := vectorError C
  symm := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    simp only [vectorError]
    rw [C.symm a c, C.symm a d, C.symm b c, C.symm b d]
    apply Prod.ext <;> dsimp <;> abel
  linear := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩
    apply Prod.ext <;> simp only [vectorError, Prod.fst_add, Prod.snd_add, C.linear] <;> abel
  nil := by
    intro x y z
    apply Prod.ext <;> simp [vectorError, C.linear, C.nil]

theorem pair_involution (two : ∀ a b, C.err a b + C.err a b = 0) :
    Function.Involutive (shearPair C) := by
  rintro ⟨a,b⟩
  simp only [shearPair, C.linear, C.right, C.nil, nil_right, add_zero,
    add_assoc, two]

theorem pair_transport (p q : A × A) :
    shearPair C (C.op p.1 q.1, C.op p.2 q.2) =
      (vectorCorrection C).op (shearPair C p) (shearPair C q) := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  apply Prod.ext <;>
    simp only [shearPair, Correction.op, vectorCorrection, vectorError, C.linear, C.right,
      C.nil, nil_right, Prod.fst_add, Prod.snd_add] <;>
    rw [C.symm c b] <;> abel

end VectorCorrection

section Projection

variable {X : Type*} [AddCommMonoid X]

def proj (x : X × X) : X × X := (x.1, 0)
def shear (x : X × X) : X × X := (x.1+x.2, x.2)

/-- In two coordinates, the swap, one shear and one projection force a
zero-unital operation to be ordinary addition. No cancellation or associativity
is assumed of the candidate. -/
theorem projection_forces_addition (op : X × X → X × X → X × X)
    (left : ∀ x, op 0 x = x) (right : ∀ x, op x 0 = x)
    (swap : ∀ x y, (op x y).swap = op x.swap y.swap)
    (pr : ∀ x y, proj (op x y) = op (proj x) (proj y))
    (sh : ∀ x y, shear (op x y) = op (shear x) (shear y)) :
    ∀ x y, op x y = x + y := by
  have axes : ∀ a b, op (a,0) (0,b) = (a,b) := by
    intro a b
    apply Prod.ext
    · have h : proj (op (a,0) (0,b)) = op (a,0) 0 := pr _ _
      rw [right] at h
      have d := congrArg Prod.fst h
      exact d
    · have h : proj (op (0,a) (b,0)) = op 0 (b,0) := pr _ _
      rw [left] at h
      have e : (op (a,0) (0,b)).swap = op (0,a) (b,0) := swap _ _
      rw [← e] at h
      have d := congrArg Prod.fst h
      exact d
  have first : ∀ a b, op (a,0) (b,0) = (a+b,0) := by
    intro a b
    have h := congrArg proj (sh (a,0) (0,b))
    rw [axes, pr] at h
    simpa [proj, shear] using h.symm
  have coords : ∀ x y, (op x y).1 = x.1 + y.1 := by
    intro x y
    have e : proj (op x y) = op (x.1,0) (y.1,0) := pr _ _
    rw [first] at e
    have d := congrArg Prod.fst e
    exact d
  intro x y
  apply Prod.ext
  · exact coords x y
  · have e := coords x.swap y.swap
    rw [← swap] at e
    exact e

end Projection


section BitPlane

abbrev BitPlane := Fin 2 × Fin 2

theorem binary_plane_extension {A H : Type*} [AddCommGroup A] [Group H]
    (q : A →+ BitPlane) (surj : Function.Surjective q)
    (f : A → H) (hf : ∀ x y, BasisPair q x y → f (x+y) = f x * f y) :
    ∃! F : A → H, (∀ x y, F (x+y) = F x * F y) ∧ (∀ x, Prim q x → F x = f x) :=
  binary_extension q surj (by decide) (by decide) f hf

def bitError (x y : BitPlane) : BitPlane :=
  (x.1*y.1 + x.1*y.2 + x.2*y.1, x.2*y.2 + x.1*y.2 + x.2*y.1)

theorem bit_table : ∀ x y : BitPlane,
    bitError x y = if x = 0 ∨ y = 0 then 0 else if x = y then x else x+y := by decide

theorem bit_additive : ∀ x y z : BitPlane,
    bitError (x+y) z = bitError x z + bitError y z := by decide

/-- Equivariance of the binary table uses only addition and injectivity. -/
theorem bit_equivariant (T : BitPlane →+ BitPlane) (inj : Function.Injective T)
    (x y : BitPlane) : T (bitError x y) = bitError (T x) (T y) := by
  have nz : ∀ x, T x = 0 ↔ x = 0 := fun v =>
    ⟨fun h => inj (h.trans (map_zero T).symm), by rintro rfl; exact map_zero T⟩
  simp only [bit_table, nz, inj.eq_iff]
  split_ifs <;> simp

theorem pair_closure : ∀ a b : BitPlane,
    (a.1*b.1, a.2*b.2) = 0 ∨ (a.1*b.1, a.2*b.2) = a ∨
    (a.1*b.1, a.2*b.2) = b ∨ (a.1*b.1, a.2*b.2) = a+b := by decide

end BitPlane


end Changes14
