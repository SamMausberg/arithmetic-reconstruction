import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/- Reconstructing a commutative ring from a relation on its plane.
   The hypotheses of the unframed theorem contain no marked points. -/

namespace Incidence

variable {R S : Type*} [CommRing R] [CommRing S]

abbrev Plane (R : Type*) := R × R
def w (x y : Plane R) : R := x.1 * y.2 - x.2 * y.1
def Same (x y z : Plane R) : Prop := w x y = w x z
def Keeps (f : Plane R → Plane S) : Prop :=
  ∀ x y z, Same x y z → Same (f x) (f y) (f z)
def Exact (f : Plane R → Plane S) : Prop :=
  ∀ x y z, Same (f x) (f y) (f z) ↔ Same x y z
def liftMap (h : R →+* S) (v : Plane R) : Plane S := (h v.1, h v.2)

theorem liftKeeps (h : R →+* S) : Keeps (liftMap h) := by
  intro x y z he
  simpa [Same, w, liftMap] using congrArg h he

theorem framed (f : Plane R → Plane S) (hf : Keeps f)
    (hf1 : f (1,0) = (1,0)) (hf2 : f (0,1) = (0,1)) :
    ∃! h : R →+* S, f = liftMap h := by
  let a := fun t : R => (f (t,0)).1
  let b := fun t : R => (f (0,t)).2
  have split (x y : R) : f (x,y) = (a x, b y) := by
    apply Prod.ext
    · have e := hf (0,1) (x,y) (x,0) (by simp [Same,w])
      simpa [Same,w,hf2,a] using e
    · have e := hf (1,0) (x,y) (0,y) (by simp [Same,w])
      simpa [Same,w,hf1,b] using e
  have a0 : a 0 = 0 := by simpa [split] using congrArg Prod.fst hf2
  have a1 : a 1 = 1 := by simpa [split] using congrArg Prod.fst hf1
  have b0 : b 0 = 0 := by simpa [split] using congrArg Prod.snd hf1
  have b1 : b 1 = 1 := by simpa [split] using congrArg Prod.snd hf2
  have eq (x : R) : b x = a x := by
    have e := hf (1,1) (x,x) (0,0) (by simp [Same,w])
    simpa [Same,w,split,a1,a0,b1,b0,sub_eq_zero] using e
  have plus (x y : R) : a (x+y) = a x + a y := by
    have e := hf (1,1) (x,x+y) (0,y) (by simp [Same,w])
    have t : a (x+y) - a x = a y := by simpa [Same,w,split,eq,a0,a1] using e
    exact (sub_eq_iff_eq_add.mp t).trans (add_comm _ _)
  have times (x y : R) : a (x*y) = a x * a y := by
    have e := hf (1,x) (y,x*y) (0,0) (by simp [Same,w])
    simpa [Same,w,split,eq,a0,a1,sub_eq_zero] using e
  let h : R →+* S := {toFun := a, map_one' := a1, map_zero' := a0,
                       map_add' := plus, map_mul' := times}
  refine ⟨h, ?_, ?_⟩
  · funext v
    rcases v with ⟨x,y⟩
    rw [split,eq]
    rfl
  · intro g hg
    apply RingHom.ext
    intro t
    change g t = (f (t,0)).1
    rw [hg]
    rfl

lemma w_add (x y z : Plane R) : w x (y+z) = w x y + w x z := by
  simp only [w, Prod.fst_add, Prod.snd_add]
  ring

lemma zero_of_surjective (f : Plane R → Plane S)
    (onto : Function.Surjective f) (hf : Keeps f) : f 0 = 0 := by
  have k (x : Plane S) : w (f 0) x = 0 := by
    obtain ⟨y,rfl⟩ := onto x
    obtain ⟨z,hz⟩ := onto 0
    have h := hf 0 y z (by simp [Same,w])
    unfold Same at h
    rw [hz] at h
    simpa [w] using h
  exact Prod.ext (by simpa [w] using k (0,1)) (by simpa [w] using k (1,0))

lemma additive (f : Plane R → Plane S) (onto : Function.Surjective f)
    (hf : Exact f) (x y : Plane R) : f (x+y) = f x + f y := by
  have keep : Keeps f := fun a b c => (hf a b c).mpr
  have z : f (0,0) = 0 := zero_of_surjective f onto keep
  let u : Plane R := (1,0)
  let v : Plane R := (0,1)
  let d : Plane R := (1,1)
  have separate (i j : Plane R) (hij : ∀ a b, Same i a b → Same j a b → a = b)
      (a b : Plane S) (hi : w (f i) a = w (f i) b) (hj : w (f j) a = w (f j) b) : a = b := by
    obtain ⟨s,rfl⟩ := onto a
    obtain ⟨t,rfl⟩ := onto b
    exact congrArg f (hij _ _ ((hf _ _ _).mp hi) ((hf _ _ _).mp hj))
  have uv : ∀ a b, Same u a b → Same v a b → a=b := by
    intro a b e g
    exact Prod.ext (by simpa [v,Same,w] using g) (by simpa [u,Same,w] using e)
  have ud : ∀ a b, Same u a b → Same d a b → a=b := by
    intro a b e g
    have p : a.2 = b.2 := by simpa [u,Same,w] using e
    exact Prod.ext (by simpa [d,Same,w,p] using g) p
  have vd : ∀ a b, Same v a b → Same d a b → a=b := by
    intro a b e g
    have p : a.1 = b.1 := by simpa [v,Same,w] using e
    exact Prod.ext p (by simpa [d,Same,w,p] using g)
  have h0 (r : R) : w (f u) (f (r,0)) = 0 := by
    have e := keep u (r,0) (0,0) (by simp [Same,u,w])
    unfold Same at e
    rw [z] at e
    simpa [w] using e
  have v0 (r : R) : w (f v) (f (0,r)) = 0 := by
    have e := keep v (0,r) (0,0) (by simp [Same,v,w])
    unfold Same at e
    rw [z] at e
    simpa [w] using e
  have split (r s : R) : f (r,s) = f (r,0) + f (0,s) := by
    apply separate u v uv
    · rw [w_add,h0,zero_add]
      exact keep _ _ _ (by simp [Same,u,w])
    · rw [w_add,v0,add_zero]
      exact keep _ _ _ (by simp [Same,v,w])
  have diag (r s : R) : w (f d) (f (r,s)) = w (f d) (f (r,0)) + w (f d) (f (0,s)) := by
    rw [split r s,w_add]
  have ha (r s : R) : f (r+s,0) = f (r,0) + f (s,0) := by
    apply separate u d ud
    · simp only [w_add,h0,zero_add]
    · have e : w (f d) (f (r+s,s)) = w (f d) (f (r,0)) :=
        keep d _ _ (by simp [Same,w,d])
      have e' : w (f d) (f (s,s)) = w (f d) (f (0,0)) :=
        keep d _ _ (by simp [Same,w,d])
      rw [diag] at e
      rw [diag s s,z] at e'
      rw [w_add,← e]
      have h : w (f d) (0 : Plane S) = 0 := by simp [w]
      rw [h] at e'
      rw [add_assoc,add_comm (w _ (f (0,s))),e',add_zero]
  have va (r s : R) : f (0,r+s) = f (0,r) + f (0,s) := by
    apply separate v d vd
    · simp only [w_add,v0,zero_add]
    · have e : w (f d) (f (s,r+s)) = w (f d) (f (0,r)) :=
        keep d _ _ (by simp [Same,w,d])
      have e' : w (f d) (f (s,s)) = w (f d) (f (0,0)) :=
        keep d _ _ (by simp [Same,w,d])
      rw [diag] at e
      rw [diag s s,z] at e'
      rw [w_add,← e]
      have h : w (f d) (0 : Plane S) = 0 := by simp [w]
      rw [h] at e'
      rw [add_comm (w _ (f (s,0))),add_assoc,e',add_zero]
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,t⟩
  change f (a+c,b+t) = f (a,b) + f (c,t)
  rw [split (a+c) (b+t),ha,va,split a b,split c t]
  abel

def scaleBy (a : R) (x : Plane R) : Plane R := (a*x.1,a*x.2)

lemma scale_faithful {a b : R} (h : ∀ v, scaleBy a v = scaleBy b v) : a=b := by
  simpa [scaleBy] using congrArg Prod.fst (h (1,0))

lemma scale_add (a b : R) (v : Plane R) :
    scaleBy (a+b) v = scaleBy a v + scaleBy b v := by
  ext <;> simp [scaleBy,add_mul]

lemma scale_mul (a b : R) (v : Plane R) :
    scaleBy (a*b) v = scaleBy a (scaleBy b v) := by
  simp [scaleBy,mul_assoc]

lemma scalar_form (T : Plane R → Plane R) (add : ∀ x y, T (x+y) = T x + T y)
    (stable : ∀ x y, w x y = 0 → w x (T y) = 0) :
    ∃ a : R, ∀ x, T x = scaleBy a x := by
  let A := fun x : R => (T (x,0)).1
  let B := fun x : R => (T (0,x)).2
  have h (x : R) : T (x,0) = (A x,0) := by
    exact Prod.ext rfl (by simpa [w] using stable (1,0) (x,0) (by simp [w]))
  have v (x : R) : T (0,x) = (0,B x) := by
    exact Prod.ext (by simpa [w] using stable (0,1) (0,x) (by simp [w])) rfl
  have split (x y : R) : T (x,y) = (A x,B y) := by
    have a := add (x,0) (0,y)
    rw [h,v] at a
    simpa [Prod.mk_add_mk] using a
  have hd (x : R) : B x = A x := by
    simpa [w,split,sub_eq_zero] using stable (1,1) (x,x) (by simp [w])
  have act (x : R) : A x = A 1*x := by
    have a := stable (1,x) (1,x) (by simp [w])
    simpa [w,split,hd,sub_eq_zero,mul_comm] using a
  refine ⟨A 1, ?_⟩
  rintro ⟨x,y⟩
  rw [split,hd,act x,act y]
  rfl

lemma inverse_exact (f : Plane R ≃ Plane S) (hf : Exact f) : Exact f.symm := by
  intro x y z
  simpa using (hf (f.symm x) (f.symm y) (f.symm z)).symm

lemma moves_scalars (f : Plane R ≃ Plane S) (hf : Exact f) (a : R) :
    ∃ b : S, ∀ x, f (scaleBy a x) = scaleBy b (f x) := by
  let T := fun x => f (scaleBy a (f.symm x))
  have ad : ∀ x y, T (x+y) = T x + T y := by
    intro x y
    have s (v u : Plane R) : scaleBy a (v+u) = scaleBy a v + scaleBy a u := by
      ext <;> simp [scaleBy,mul_add]
    unfold T
    rw [additive f.symm f.symm.surjective (inverse_exact f hf), s, additive f f.surjective hf]
  have st : ∀ x y, w x y = 0 → w x (T y) = 0 := by
    intro x y
    obtain ⟨r,rfl⟩ := f.surjective x
    obtain ⟨s,rfl⟩ := f.surjective y
    have z := zero_of_surjective f f.surjective (fun i j k => (hf i j k).mpr)
    intro h
    have h' : w r s = 0 := by
      have e : Same (f r) (f s) (f 0) := by rw [z]; simpa [Same,w] using h
      simpa [Same,w] using (hf _ _ _).mp e
    have e : Same r (scaleBy a s) 0 := by
      have t : w r (scaleBy a s) = a * w r s := by simp only [w,scaleBy]; ring
      unfold Same
      rw [t,h']
      simp [w]
    have ee := (hf _ _ _).mpr e
    rw [z] at ee
    simpa [T,Same,w] using ee
  obtain ⟨b,hb⟩ := scalar_form T ad st
  exact ⟨b, fun x => by simpa [T] using hb (f x)⟩

theorem recover (f : Plane R ≃ Plane S) (hf : Exact f) :
    ∃ σ : R ≃+* S, ∀ a x, f (scaleBy a x) = scaleBy (σ a) (f x) := by
  classical
  obtain ⟨s,hs⟩ := Classical.axiomOfChoice (moves_scalars f hf)
  have bij : Function.Bijective s := by
    constructor
    · intro a b h
      apply scale_faithful
      intro x
      apply f.injective
      rw [hs,hs,h]
    · intro b
      obtain ⟨a,ha⟩ := moves_scalars f.symm (inverse_exact f hf) b
      refine ⟨a, scale_faithful ?_⟩
      intro v
      obtain ⟨x,rfl⟩ := f.surjective v
      rw [← hs]
      simpa using (congrArg f (ha (f x))).symm
  have add : ∀ a b, s (a+b) = s a + s b := by
    intro a b
    apply scale_faithful
    intro v
    obtain ⟨x,rfl⟩ := f.surjective v
    rw [← hs,scale_add,additive f f.surjective hf,hs,hs,scale_add]
  have mul : ∀ a b, s (a*b) = s a * s b := by
    intro a b
    apply scale_faithful
    intro v
    obtain ⟨x,rfl⟩ := f.surjective v
    rw [← hs,scale_mul,hs,hs,scale_mul]
  let e : R ≃+* S :=
    { Equiv.ofBijective s bij with map_add' := add, map_mul' := mul }
  exact ⟨e,hs⟩

end Incidence
