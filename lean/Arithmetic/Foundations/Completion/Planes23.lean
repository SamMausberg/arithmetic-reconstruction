import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Abel

/-!
# The first two coefficients in a binary projective-plane lift

For incidence systems with the plane axioms used in the paper we construct
the two elementary row and column moves. They make the two linear terms
invisible and their product equal to a specified matrix unit. We then
solve the remaining linear equation by moving pairs of flags along paths.
The rank factorization and the passage to series are outside this file.
-/

namespace Planes23
open Matrix Finset

/-- The spare choices hold in every finite projective plane of order greater than two. -/
structure Plane (I J : Type*) where
  on : I → J → Prop
  join : ∀ x y, ∃ L, on x L ∧ on y L
  meet : ∀ L H, ∃ x, on x L ∧ on x H
  uniqueLine : ∀ {x y L H}, x ≠ y → on x L → on y L → on x H → on y H → L = H
  extraPoint : ∀ L x y, ∃ z, on z L ∧ z ≠ x ∧ z ≠ y
  extraLine : ∀ x L H G, ∃ A, on x A ∧ A ≠ L ∧ A ≠ H ∧ A ≠ G

namespace Plane
variable {I J : Type*} (G : Plane I J)
variable {K : Type*} [Field K]

abbrev Edge := {e : I × J // G.on e.1 e.2}

theorem uniquePoint {x y : I} {H L : J} (ne : H ≠ L)
    (xa : G.on x H) (ya : G.on y H) (xb : G.on x L) (yb : G.on y L) : x = y := by
  by_contra h
  exact ne (G.uniqueLine h xa ya xb yb)

variable (B : Matrix I J K)
variable (entry : ∀ x H, G.on x H → B x H = 0)
variable (away : ∀ x H, ¬ G.on x H → B x H = 1)

include entry away in
theorem rowRestriction {x a : I} {L H : J} (xa : x ≠ a)
    (xl : G.on x L) (al : G.on a L) (xh : G.on x H) [Decidable (H = L)] :
    B a H = if H = L then 0 else 1 := by
  split
  · subst H
    exact entry _ _ al
  · rename_i neq
    exact away _ _ (fun ah => neq (G.uniqueLine xa xh ah xl al))

include entry away in
theorem colRestriction {x w : I} {H A : J} (ha : H ≠ A)
    (wh : G.on w H) (wa : G.on w A) (xh : G.on x H) [Decidable (x = w)] :
    B x A = if x = w then 0 else 1 := by
  split
  · subst x
    exact entry _ _ wa
  · rename_i neq
    exact away _ _ (fun xa => neq (G.uniquePoint ha xh wh xa wa))

variable [Fintype I] [Fintype J]

/-- Restriction of the first variation to the incidence positions. -/
def tangent (P : Matrix I I K) (Q : Matrix J J K) (e : G.Edge) : K :=
  (P * B + B * Q) e.val.1 e.val.2

def attainable (f : G.Edge → K) : Prop :=
  ∃ (P : Matrix I I K) (Q : Matrix J J K), G.tangent B P Q = f

noncomputable def unit (e f : G.Edge) : K := by
  classical
  exact if f = e then 1 else 0

variable [DecidableEq I] [DecidableEq J]

include entry away in
theorem rowPair (e f : G.Edge) (same : e.val.1 = f.val.1) :
    G.attainable B (G.unit e - G.unit f) := by
  classical
  rcases e with ⟨⟨x,L⟩,xl⟩
  rcases f with ⟨⟨y,H⟩,yh⟩
  change x = y at same
  subst y
  obtain ⟨a,al,ax,_⟩ := G.extraPoint L x x
  obtain ⟨b,bh,bx,_⟩ := G.extraPoint H x x
  refine ⟨single x b 1 - single x a 1, 0, ?_⟩
  funext g
  rcases g with ⟨⟨z,A⟩,za⟩
  by_cases zx : z = x
  · subst z
    simp only [tangent, Matrix.sub_mul, Matrix.mul_zero, add_zero,
      sub_apply, single_mul_apply_same, one_mul, Pi.sub_apply, unit,
      Subtype.mk.injEq, Prod.mk.injEq, true_and]
    rw [G.rowRestriction B entry away bx.symm yh bh za,
      G.rowRestriction B entry away ax.symm xl al za]
    split_ifs <;> simp
  · simp [tangent, Matrix.sub_mul, zx, unit]

include entry away in
theorem colPair (e f : G.Edge) (same : e.val.2 = f.val.2) :
    G.attainable B (G.unit e - G.unit f) := by
  classical
  rcases e with ⟨⟨x,H⟩,xh⟩
  rcases f with ⟨⟨w,L⟩,wl⟩
  change H = L at same
  subst L
  obtain ⟨A,xa,ah,_⟩ := G.extraLine x H H H
  obtain ⟨C,wc,ch,_⟩ := G.extraLine w H H H
  refine ⟨0,single C H 1 - single A H 1, ?_⟩
  funext g
  rcases g with ⟨⟨z,F⟩,zf⟩
  by_cases fh : F = H
  · subst F
    simp only [tangent, Matrix.mul_sub, Matrix.zero_mul, zero_add,
      sub_apply, mul_single_apply_same, mul_one, Pi.sub_apply, unit,
      Subtype.mk.injEq, Prod.mk.injEq, and_true]
    rw [G.colRestriction B entry away ch.symm wl wc zf,
      G.colRestriction B entry away ah.symm xh xa zf]
    split_ifs <;> simp
  · simp [tangent, Matrix.mul_sub, fh, unit]

omit [DecidableEq I] [DecidableEq J] in
theorem attainableAdd {f g : G.Edge → K} (hf : G.attainable B f) (hg : G.attainable B g) :
    G.attainable B (f + g) := by
  obtain ⟨P,Q,rfl⟩ := hf
  obtain ⟨P',Q',rfl⟩ := hg
  refine ⟨P + P',Q + Q',?_⟩
  funext e
  simp only [tangent, Matrix.add_mul, Matrix.mul_add, add_apply, Pi.add_apply]
  abel

include entry away in
theorem path (e f : G.Edge) : G.attainable B (G.unit e - G.unit f) := by
  obtain ⟨L,hx,hy⟩ := G.join e.val.1 f.val.1
  let a : G.Edge := ⟨(e.val.1,L),hx⟩
  let b : G.Edge := ⟨(f.val.1,L),hy⟩
  have r := G.attainableAdd B (G.rowPair B entry away e a rfl)
    (G.attainableAdd B (G.colPair B entry away a b rfl) (G.rowPair B entry away b f rfl))
  rwa [sub_add_sub_cancel, sub_add_sub_cancel] at r

include entry away in
theorem quadratic (e : G.Edge) :
    ∃ (P : Matrix I I K) (Q : Matrix J J K),
      G.tangent B P Q = 0 ∧ P * B * Q = single e.val.1 e.val.2 1 := by
  rcases e with ⟨⟨x,H⟩,xh⟩
  obtain ⟨L,xl,lh,_⟩ := G.extraLine x H H H
  obtain ⟨a,al,ax,_⟩ := G.extraPoint L x x
  obtain ⟨b,bl,bx,ba⟩ := G.extraPoint L x a
  obtain ⟨w,wh,wx,_⟩ := G.extraPoint H x x
  obtain ⟨A,wa,aa⟩ := G.join w a
  obtain ⟨D,wd,bd⟩ := G.join w b
  obtain ⟨C,wc,ch,ca,cd⟩ := G.extraLine w H A D
  have wl : ¬ G.on w L := fun h => wx (G.uniquePoint lh h xl wh xh)
  have aw : a ≠ w := by intro h; exact wl (h ▸ al)
  have bw : b ≠ w := by intro h; exact wl (h ▸ bl)
  have ah : A ≠ H := by
    intro h
    subst A
    exact ax (G.uniquePoint lh al xl aa xh)
  have na : ¬ G.on a C := fun h => ca (G.uniqueLine aw h wc aa wa)
  have nc : ¬ G.on b C := fun h => cd (G.uniqueLine bw h wc bd wd)
  have nb : ¬ G.on b A := by
    intro h
    exact wl ((G.uniqueLine ba h aa bl al) ▸ wa)
  refine ⟨single x b 1 - single x a 1, single A H 1 - single C H 1, ?_, ?_⟩
  · funext f
    rcases f with ⟨⟨y,M⟩,yx⟩
    have r : ((single x b (1:K) - single x a (1:K)) * B) y M = 0 := by
      by_cases hy : y = x
      · subst y
        simp only [Matrix.sub_mul, sub_apply, single_mul_apply_same, one_mul]
        rw [G.rowRestriction B entry away ax.symm xl al yx,
          G.rowRestriction B entry away bx.symm xl bl yx, sub_self]
      · simp [Matrix.sub_mul,hy]
    have s : (B * (single A H (1:K) - single C H (1:K))) y M = 0 := by
      by_cases hm : M = H
      · subst M
        simp only [Matrix.mul_sub, sub_apply, mul_single_apply_same, mul_one]
        rw [G.colRestriction B entry away ah.symm wh wa yx,
          G.colRestriction B entry away ch.symm wh wc yx, sub_self]
      · simp [Matrix.mul_sub,hm]
    exact (congrArg₂ (· + ·) r s).trans (zero_add 0)
  · simp [Matrix.sub_mul, Matrix.mul_sub, away _ _ nc, away _ _ na,
      away _ _ nb, entry _ _ aa]

variable [Fintype G.Edge]

include entry away in
theorem zeroSum (root : G.Edge) (f : G.Edge → K) (hs : ∑ e, f e = 0) :
    G.attainable B f := by
  classical
  have h : ∀ e : G.Edge, ∃ P Q, G.tangent B P Q = G.unit e - G.unit root :=
    fun e => G.path B entry away e root
  choose P Q hh using h
  refine ⟨∑ e, f e • P e, ∑ e, f e • Q e, ?_⟩
  funext i
  calc
    _ = ∑ e, f e * (G.tangent B (P e) (Q e) i) := by
      simp only [tangent, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, mul_add, Finset.sum_add_distrib]
    _ = ∑ e, f e * (G.unit e i - G.unit root i) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [hh]
      rfl
    _ = f i := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, zero_mul, sub_zero]
      simp [unit]

include entry away in
theorem rootCorrection (root : G.Edge) (mass : ∑ _ : G.Edge, (1 : K) = 1) :
    ∃ (P₀ P : Matrix I I K) (Q₀ Q : Matrix J J K),
      G.tangent B P₀ Q₀ = 0 ∧
      ∀ e : G.Edge, G.tangent B P Q e + (P₀ * B * Q₀) e.val.1 e.val.2 = 1 := by
  classical
  obtain ⟨P₀,Q₀,h0,hprod⟩ := G.quadratic B entry away root
  have hs : ∑ e : G.Edge, ((1 : K) - G.unit root e) = 0 := by
    rw [Finset.sum_sub_distrib,mass]
    rw [Finset.sum_eq_single root]
    · simp [unit]
    · intro e _ hne; simp [unit,hne]
    · simp
  obtain ⟨P,Q,h⟩ := G.zeroSum B entry away root _ hs
  refine ⟨P₀,P,Q₀,Q,h0,?_⟩
  intro e
  rw [h,hprod]
  rcases root with ⟨⟨x,H⟩,hx⟩
  rcases e with ⟨⟨y,L⟩,hy⟩
  simp [unit,Matrix.single,eq_comm]


omit [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] in
theorem unitTotal (a : G.Edge) : ∑ e, G.unit a e = (1:K) := by
  classical
  rw [Finset.sum_eq_single a]
  · simp [unit]
  · intro e _ hne
    simp [unit,hne]
  · simp

/- An even order gives one in the coefficient field for each valency. -/
variable (vp : ∀ x, (∑ e : G.Edge, if e.val.1 = x then (1:K) else 0) = 1)
variable (vl : ∀ H, (∑ e : G.Edge, if e.val.2 = H then (1:K) else 0) = 1)

include entry away vp in
omit [DecidableEq J] [Fintype I] [Fintype J] in
theorem pencilTotal (x a : I) :
    (∑ e : G.Edge, if e.val.1 = x then B a e.val.2 else 0) = 0 := by
  classical
  by_cases h : x = a
  · subst a
    apply Finset.sum_eq_zero
    rintro ⟨⟨i,L⟩,hi⟩ _
    by_cases eq : i = x
    · subst i
      simp [entry _ _ hi]
    · simp [eq]
  obtain ⟨L,xl,al⟩ := G.join x a
  let edge : G.Edge := ⟨(x,L),xl⟩
  have eq : ∀ e : G.Edge, (if e.val.1 = x then B a e.val.2 else 0) =
        (if e.val.1 = x then 1 else 0) - G.unit edge e := by
    rintro ⟨⟨i,H⟩,hi⟩
    by_cases ix : i = x
    · subst i
      simp only [if_true]
      rw [G.rowRestriction B entry away h xl al hi]
      by_cases hl : H = L <;> simp [unit,edge,hl]
    · simp [unit,edge,ix]
  simp_rw [eq]
  rw [Finset.sum_sub_distrib,vp,G.unitTotal,sub_self]

include entry away vl in
omit [DecidableEq I] [Fintype I] [Fintype J] in
theorem lineTotal (H A : J) :
    (∑ e : G.Edge, if e.val.2 = H then B e.val.1 A else 0) = 0 := by
  classical
  by_cases h : H = A
  · subst A
    apply Finset.sum_eq_zero
    rintro ⟨⟨i,L⟩,hi⟩ _
    by_cases eq : L = H
    · subst L
      simp [entry _ _ hi]
    · simp [eq]
  obtain ⟨x,xh,xa⟩ := G.meet H A
  let edge : G.Edge := ⟨(x,H),xh⟩
  have eq : ∀ e : G.Edge, (if e.val.2 = H then B e.val.1 A else 0) =
        (if e.val.2 = H then 1 else 0) - G.unit edge e := by
    rintro ⟨⟨i,L⟩,hi⟩
    by_cases lh : L = H
    · subst L
      simp only [if_true]
      rw [G.colRestriction B entry away h xh xa hi]
      by_cases ix : i = x <;> simp [unit,edge,ix]
    · simp [unit,edge,lh]
  simp_rw [eq]
  rw [Finset.sum_sub_distrib,vl,G.unitTotal,sub_self]

include entry away vp vl in
theorem totalTangent (P : Matrix I I K) (Q : Matrix J J K) :
    ∑ e, G.tangent B P Q e = 0 := by
  classical
  simp only [tangent,Matrix.add_apply,Finset.sum_add_distrib]
  have hp : ∑ e : G.Edge, (P * B) e.val.1 e.val.2 = 0 := by
    calc
      _ = ∑ e : G.Edge, ∑ x, ∑ a, P x a *
          (if e.val.1 = x then B a e.val.2 else 0) := by
        apply Finset.sum_congr rfl
        intro e _
        rw [Finset.sum_eq_single e.val.1]
        · simp [Matrix.mul_apply]
        · intro i _ ne
          simp [Ne.symm ne]
        · simp
      _ = 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro x _
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro a _
        rw [← Finset.mul_sum,G.pencilTotal B entry away vp,mul_zero]
  have hq : ∑ e : G.Edge, (B * Q) e.val.1 e.val.2 = 0 := by
    calc
      _ = ∑ e : G.Edge, ∑ H, ∑ A,
          (if e.val.2 = H then B e.val.1 A else 0) * Q A H := by
        apply Finset.sum_congr rfl
        intro e _
        rw [Finset.sum_eq_single e.val.2]
        · simp [Matrix.mul_apply]
        · intro H _ ne
          simp [Ne.symm ne]
        · simp
      _ = 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro H _
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro A _
        rw [← Finset.sum_mul,G.lineTotal B entry away vl,zero_mul]
  rw [hp,hq,zero_add]

include entry away vp vl in
theorem imageCriterion (root : G.Edge) (f : G.Edge → K) :
    G.attainable B f ↔ ∑ e, f e = 0 := by
  constructor
  · rintro ⟨P,Q,rfl⟩
    exact G.totalTangent B entry away vp vl P Q
  exact G.zeroSum B entry away root f

include entry away vp vl in
theorem noIntegralCorrection (mass : ∑ _ : G.Edge, (1:K) = 1) :
    ¬ G.attainable B (fun _ => 1) := by
  rintro ⟨P,Q,h⟩
  have z := G.totalTangent B entry away vp vl P Q
  rw [h,mass] at z
  exact one_ne_zero z

end Plane
end Planes23
