import Mathlib.LinearAlgebra.Prod

/-!
# The four-term splice

The two sides of the middle map are representations of the two projections
on consecutive triples and their transposes. Commuting with these two
operators is the module-map condition. This file works over an arbitrary
ring of scalars. No finite dimension, choice of basis or characteristic
assumption is used.
-/

namespace Splice16

abbrev W (V : Type*) := V × V × V
abbrev T (V : Type*) := V × V × V × V
abbrev L (V : Type*) := W V × T V
abbrev D (V : Type*) := T V × W V

variable {K V U : Type*} [Ring K]
  [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]

def lx (w : W V) : T V := (w.1, w.2.1, w.2.2, 0)
def ly (w : W V) : T V := (0, w)
def rx (t : T V) : W V := (t.1, t.2.1, t.2.2.1)
def ry (t : T V) : W V := t.2

def triple (p : V →ₗ[K] U) : W V →ₗ[K] W U := p.prodMap (p.prodMap p)
def quad (p : V →ₗ[K] U) : T V →ₗ[K] T U := p.prodMap (triple p)

def entry (p : W V →ₗ[K] W U) : V →ₗ[K] U :=
  (LinearMap.fst K U (U × U)).comp (p.comp (LinearMap.inl K V (V × V)))

/-- On the right, each consecutive triple determines three of the four outputs. -/
theorem projections (p : W V →ₗ[K] W U) (q : T V →ₗ[K] T U)
    (hx : ∀ t, p (rx t) = rx (q t)) (hy : ∀ t, p (ry t) = ry (q t)) :
    p = triple (entry p) ∧ q = quad (entry p) := by
  have xy (a b c d : V) :
      (p (a,b,c)).2.1 = (p (b,c,d)).1 ∧
      (p (a,b,c)).2.2 = (p (b,c,d)).2.1 := by
    change (p (rx (a,b,c,d))).2.1 = (p (ry (a,b,c,d))).1 ∧
      (p (rx (a,b,c,d))).2.2 = (p (ry (a,b,c,d))).2.1
    rw [hx, hy]
    exact ⟨rfl, rfl⟩
  have head (a b c : V) : (p (a,b,c)).1 = entry p a := by
    change (p (a,b,c)).1 = (p (a,0,0)).1
    rw [← (xy 0 a b c).1, ← (xy 0 0 a b).2,
        ← (xy 0 a 0 0).1, ← (xy 0 0 a 0).2]
  have hp : p = triple (entry p) := by
    apply LinearMap.ext
    rintro ⟨a,b,c⟩
    exact Prod.ext (head _ _ _) (Prod.ext
      ((xy a b c 0).1.trans (head _ _ _))
      ((xy a b c 0).2.trans ((xy b c 0 0).1.trans (head _ _ _))))
  refine ⟨hp, ?_⟩
  apply LinearMap.ext
  rintro ⟨a,b,c,d⟩
  apply Prod.ext
  · change (rx (q (a,b,c,d))).1 = entry p a
    rw [← hx]
    exact head _ _ _
  · change ry (q (a,b,c,d)) = triple (entry p) (b,c,d)
    rw [← hy, ← hp]
    rfl

/-- On the left the two embeddings overlap on their middle coordinates. -/
theorem inclusions (p : W V →ₗ[K] W U) (q : T V →ₗ[K] T U)
    (hx : ∀ w, q (lx w) = lx (p w)) (hy : ∀ w, q (ly w) = ly (p w)) :
    p = triple (entry p) ∧ q = quad (entry p) := by
  have eq (a b : V) : lx (p (0,a,b)) = ly (p (a,b,0)) :=
    (hx (0,a,b)).symm.trans (hy (a,b,0))
  have e (a b : V) :
      (p (0,a,b)).1 = 0 ∧ (p (0,a,b)).2.1 = (p (a,b,0)).1 ∧
      (p (0,a,b)).2.2 = (p (a,b,0)).2.1 ∧ (p (a,b,0)).2.2 = 0 :=
    ⟨congrArg Prod.fst (eq a b),
     congrArg (fun t => t.2.1) (eq a b),
     congrArg (fun t => t.2.2.1) (eq a b),
     (congrArg (fun t => t.2.2.2) (eq a b)).symm⟩
  have a1 (a : V) : p (a,0,0) = (entry p a,0,0) := by
    exact Prod.ext rfl (Prod.ext
      ((e a 0).2.2.1.symm.trans (e 0 a).2.2.2) (e a 0).2.2.2)
  have a2 (a : V) : p (0,a,0) = (0,entry p a,0) :=
    Prod.ext (e a 0).1 (Prod.ext (e a 0).2.1 (e 0 a).2.2.2)
  have a3 (a : V) : p (0,0,a) = (0,0,entry p a) :=
    Prod.ext (e 0 a).1 (Prod.ext ((e 0 a).2.1.trans (e a 0).1)
      ((e 0 a).2.2.1.trans (e a 0).2.1))
  have hp : p = triple (entry p) := by
    apply LinearMap.ext
    rintro ⟨a,b,c⟩
    calc
      p (a,b,c) = p ((a,0,0) + (0,b,0) + (0,0,c)) := by simp
      _ = _ := by rw [map_add, map_add, a1, a2, a3]; simp [triple]
  refine ⟨hp, ?_⟩
  apply LinearMap.ext
  rintro ⟨a,b,c,d⟩
  calc
    q (a,b,c,d) = q (lx (a,b,c) + ly (0,0,d)) := by simp [lx, ly]
    _ = lx (p (a,b,c)) + ly (p (0,0,d)) := by rw [map_add, hx, hy]
    _ = _ := by rw [a3, DFunLike.congr_fun hp (a,b,c)]; simp [lx, ly, quad, triple]


def shear (X Y : V →ₗ[K] V) (w : W V) : W V :=
  (w.1 + X w.2.1 + Y w.2.2, w.2)

/-- Chain maps for T → L → D → T, with the two module actions on L and D. -/
structure Chain (X Y : V →ₗ[K] V) (X' Y' : U →ₗ[K] U) where
  one : T V →ₗ[K] T U
  two : L V →ₗ[K] L U
  three : D V →ₗ[K] D U
  four : T V →ₗ[K] T U
  left_x : ∀ a : L V, two (0, lx a.1) = (0, lx (two a).1)
  left_y : ∀ a : L V, two (0, ly a.1) = (0, ly (two a).1)
  right_x : ∀ b : D V, three (0, rx b.1) = (0, rx (three b).1)
  right_y : ∀ b : D V, three (0, ry b.1) = (0, ry (three b).1)
  first : ∀ t, two (0,t) = (0, one t)
  middle : ∀ a : L V, three (0, shear X Y a.1) = (0, shear X' Y' (two a).1)
  last : ∀ b : D V, (three b).1 = four b.1

variable {X Y : V →ₗ[K] V} {X' Y' : U →ₗ[K] U}

namespace Chain

def left (f : Chain X Y X' Y') : W V →ₗ[K] W U :=
  (LinearMap.fst K (W U) (T U)).comp (f.two.comp (LinearMap.inl K (W V) (T V)))

def right (f : Chain X Y X' Y') : W V →ₗ[K] W U :=
  (LinearMap.snd K (T U) (W U)).comp (f.three.comp (LinearMap.inr K (T V) (W V)))

def read (f : Chain X Y X' Y') : V →ₗ[K] U := entry f.right

theorem left_diag (f : Chain X Y X' Y') :
    f.left = triple (entry f.left) ∧ f.one = quad (entry f.left) := by
  apply inclusions
  · intro w
    exact congrArg Prod.snd ((f.first (lx w)).symm.trans (f.left_x (w,0)))
  · intro w
    exact congrArg Prod.snd ((f.first (ly w)).symm.trans (f.left_y (w,0)))

theorem right_diag (f : Chain X Y X' Y') :
    f.right = triple f.read ∧ f.four = quad f.read := by
  apply projections
  · intro t
    have h := f.right_x (t,0)
    rw [f.last] at h
    exact congrArg Prod.snd h
  · intro t
    have h := f.right_y (t,0)
    rw [f.last] at h
    exact congrArg Prod.snd h

theorem square (f : Chain X Y X' Y') (w : W V) :
    f.right (shear X Y w) = shear X' Y' (f.left w) :=
  congrArg Prod.snd (f.middle (w,0))

theorem shared (f : Chain X Y X' Y') : f.read = entry f.left := by
  apply LinearMap.ext
  intro a
  have h := f.square (a,0,0)
  rw [f.right_diag.1, f.left_diag.1] at h
  simpa [triple, shear] using congrArg Prod.fst h

/-- The induced map on a single shared coordinate intertwines both inputs. -/
theorem intertwines (f : Chain X Y X' Y') :
    (∀ a, f.read (X a) = X' (f.read a)) ∧ (∀ a, f.read (Y a) = Y' (f.read a)) := by
  constructor
  · intro a
    have h := f.square (0,a,0)
    rw [f.right_diag.1, f.left_diag.1, ← f.shared] at h
    simpa [triple, shear] using congrArg Prod.fst h
  · intro a
    have h := f.square (0,0,a)
    rw [f.right_diag.1, f.left_diag.1, ← f.shared] at h
    simpa [triple, shear] using congrArg Prod.fst h

/-- Every simultaneous intertwiner lifts without a choice. -/
def lift (p : V →ₗ[K] U)
    (hx : ∀ a, p (X a) = X' (p a)) (hy : ∀ a, p (Y a) = Y' (p a)) :
    Chain X Y X' Y' where
  one := quad p
  two := (triple p).prodMap (quad p)
  three := (quad p).prodMap (triple p)
  four := quad p
  left_x := by intro a; simp [lx, quad, triple]
  left_y := by intro a; simp [ly, quad]
  right_x := by intro b; simp [rx, quad, triple]
  right_y := by intro b; simp [ry, quad]
  first := by intro t; simp
  middle := by intro a; simp [triple, shear, hx, hy]
  last := by intro b; rfl

theorem read_lift (p : V →ₗ[K] U)
    (hx : ∀ a, p (X a) = X' (p a)) (hy : ∀ a, p (Y a) = Y' (p a)) :
    (lift p hx hy).read = p := by
  apply LinearMap.ext
  intro a
  rfl


/-- Homotopy components commute with x,y. On first and last terms both
actions are zero. The last four equations are the chain homotopy equations. -/
structure Homotopy (f g : Chain X Y X' Y') where
  h₂ : L V →ₗ[K] T U
  h₃ : D V →ₗ[K] L U
  h₄ : T V →ₗ[K] D U
  x₂ : ∀ w, h₂ (0, lx w) = 0
  y₂ : ∀ w, h₂ (0, ly w) = 0
  x₃ : ∀ b : D V, h₃ (0, rx b.1) = (0, lx (h₃ b).1)
  y₃ : ∀ b : D V, h₃ (0, ry b.1) = (0, ly (h₃ b).1)
  x₄ : ∀ t, rx (h₄ t).1 = 0
  y₄ : ∀ t, ry (h₄ t).1 = 0
  eq₁ : ∀ t, f.one t - g.one t = h₂ (0,t)
  eq₂ : ∀ a : L V, f.two a - g.two a = (0,h₂ a) + h₃ (0, shear X Y a.1)
  eq₃ : ∀ b : D V, f.three b - g.three b = (0,shear X' Y' (h₃ b).1) + h₄ b.1
  eq₄ : ∀ b, f.four b - g.four b = (h₄ b).1

theorem read_eq_of_homotopy {f g : Chain X Y X' Y'} (h : Homotopy f g) :
    f.read = g.read := by
  have van (w : W V) : (h.h₃ (0,w)).1 = 0 := by
    obtain ⟨a,b,c⟩ := w
    exact congrArg Prod.fst (h.x₃ ((a,b,c,0),0))
  have hr : f.right = g.right := by
    apply LinearMap.ext
    intro w
    have e := h.eq₃ (0,w)
    change f.three (0,w) - g.three (0,w) =
      (0,shear X' Y' (h.h₃ (0,w)).1) + h.h₄ 0 at e
    rw [van, map_zero, add_zero] at e
    have e0 : shear X' Y' 0 = 0 := by simp [shear]
    rw [e0] at e
    exact congrArg Prod.snd (sub_eq_zero.mp e)
  exact congrArg entry hr

theorem two_fst (f : Chain X Y X' Y') (a : L V) :
    (f.two a).1 = triple f.read a.1 := by
  have h : f.two a = f.two (a.1, 0) + f.two (0, a.2) := by
    rw [← map_add]
    simp
  rw [h,f.first]
  change f.left a.1 + 0 = _
  rw [add_zero, f.left_diag.1, ← f.shared]

theorem three_snd (f : Chain X Y X' Y') (b : D V) :
    (f.three b).2 = (f.three (b.1,0)).2 + triple f.read b.2 := by
  have h : f.three b = f.three (b.1, 0) + f.three (0, b.2) := by
    rw [← map_add]
    simp
  rw [h,← f.right_diag.1]
  rfl

/-- Once the diagonal agrees, the difference of the maps consists of two
shears. Both are removed by the outside components of a homotopy. -/
def homotopy_of_read_eq {f g : Chain X Y X' Y'} (h : f.read = g.read) :
    Homotopy f g where
  h₂ := (LinearMap.snd K (W U) (T U)).comp (f.two - g.two)
  h₃ := 0
  h₄ := (LinearMap.inr K (T U) (W U)).comp
    ((LinearMap.snd K (T U) (W U)).comp
      ((f.three - g.three).comp (LinearMap.inl K (T V) (W V))))
  x₂ := by intro w; simp [f.first, g.first, f.left_diag.2, g.left_diag.2,
    ← f.shared, ← g.shared, h]
  y₂ := by intro w; simp [f.first, g.first, f.left_diag.2, g.left_diag.2,
    ← f.shared, ← g.shared, h]
  x₃ := by intro b; simp [lx]; rfl
  y₃ := by intro b; simp [ly]; rfl
  x₄ := by intro t; rfl
  y₄ := by intro t; rfl
  eq₁ := by intro t; simp [f.first, g.first]
  eq₂ := by
    intro a
    apply Prod.ext
    · simp [f.two_fst, g.two_fst, h]
    · simp
  eq₃ := by
    intro b
    apply Prod.ext
    · simp [f.last, g.last, f.right_diag.2, g.right_diag.2, h]
    · simp only [Prod.snd_sub, Prod.snd_add, LinearMap.zero_apply,
        LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.inr_apply,
        LinearMap.inl_apply, LinearMap.sub_apply]
      rw [f.three_snd b, g.three_snd b, h]
      simp [shear]
  eq₄ := by intro b; simp [f.right_diag.2, g.right_diag.2, h]

theorem homotopy_iff (f g : Chain X Y X' Y') :
    Nonempty (Homotopy f g) ↔ f.read = g.read :=
  ⟨fun ⟨h⟩ => read_eq_of_homotopy h, fun h => ⟨homotopy_of_read_eq h⟩⟩


variable {S : Type*} [AddCommGroup S] [Module K S] {X'' Y'' : S →ₗ[K] S}

/-- Composition does not introduce an additional parameter in the middle. -/
def comp (g : Chain X' Y' X'' Y'') (f : Chain X Y X' Y') : Chain X Y X'' Y'' where
  one := g.one.comp f.one
  two := g.two.comp f.two
  three := g.three.comp f.three
  four := g.four.comp f.four
  left_x := by intro a; simp only [LinearMap.comp_apply, f.left_x, g.left_x]
  left_y := by intro a; simp only [LinearMap.comp_apply, f.left_y, g.left_y]
  right_x := by intro b; simp only [LinearMap.comp_apply, f.right_x, g.right_x]
  right_y := by intro b; simp only [LinearMap.comp_apply, f.right_y, g.right_y]
  first := by intro t; simp only [LinearMap.comp_apply, f.first, g.first]
  middle := by intro a; simp only [LinearMap.comp_apply, f.middle, g.middle]
  last := by intro b; simp only [LinearMap.comp_apply, g.last, f.last]

theorem read_comp (g : Chain X' Y' X'' Y'') (f : Chain X Y X' Y') :
    (g.comp f).read = g.read.comp f.read := by
  have e : (g.comp f).right = g.right.comp f.right := by
    apply LinearMap.ext
    intro w
    have eq : f.three (0,w) = (0,f.right w) :=
      Prod.ext ((f.last (0,w)).trans (map_zero f.four)) rfl
    change (g.three (f.three (0,w))).2 = (g.three (0,f.right w)).2
    rw [eq]
  change entry (g.comp f).right = _
  rw [e,g.right_diag.1,f.right_diag.1]
  apply LinearMap.ext
  intro v
  rfl

def identity (X Y : V →ₗ[K] V) : Chain X Y X Y :=
  lift LinearMap.id (by intro; rfl) (by intro; rfl)

theorem read_identity (X Y : V →ₗ[K] V) :
    (identity X Y).read = LinearMap.id := by
  exact read_lift _ _ _

/-- Homotopy equivalence of the four-term splices is simultaneous similarity. -/
theorem classification :
    (∃ (f : Chain X Y X' Y') (g : Chain X' Y' X Y),
      Nonempty (Homotopy (g.comp f) (identity X Y)) ∧
      Nonempty (Homotopy (f.comp g) (identity X' Y'))) ↔
    ∃ p : V ≃ₗ[K] U, (∀ a, p (X a) = X' (p a)) ∧ (∀ a, p (Y a) = Y' (p a)) := by
  constructor
  · rintro ⟨f,g,h₁,h₂⟩
    rw [homotopy_iff, read_comp, read_identity] at h₁ h₂
    let p : V ≃ₗ[K] U := {
      toLinearMap := f.read
      invFun := g.read
      left_inv := fun v => DFunLike.congr_fun h₁ v
      right_inv := fun u => DFunLike.congr_fun h₂ u }
    exact ⟨p, f.intertwines⟩
  · rintro ⟨p,hx,hy⟩
    have ix : ∀ a, p.symm (X' a) = X (p.symm a) := by
      intro a
      apply p.injective
      rw [hx,p.apply_symm_apply,p.apply_symm_apply]
    have iy : ∀ a, p.symm (Y' a) = Y (p.symm a) := by
      intro a
      apply p.injective
      rw [hy,p.apply_symm_apply,p.apply_symm_apply]
    refine ⟨lift p.toLinearMap hx hy, lift p.symm.toLinearMap ix iy, ?_, ?_⟩
    · rw [homotopy_iff, read_comp, read_lift, read_lift, read_identity]
      exact LinearMap.ext (fun a => p.symm_apply_apply a)
    · rw [homotopy_iff, read_comp, read_lift, read_lift, read_identity]
      exact LinearMap.ext (fun a => p.apply_symm_apply a)

end Chain
end Splice16
