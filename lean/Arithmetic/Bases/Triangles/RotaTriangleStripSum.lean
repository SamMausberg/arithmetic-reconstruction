import Arithmetic.Bases.Triangles.RotaTriangleStripCount

/-!
# Signed edge identity

Counting each coordinate pair with multiplicity, the negative faces
are precisely the residual edges plus the positive faces. No injectivity
outside the anchors is needed for the identity.
-/
noncomputable section
open scoped Classical
namespace Rota.Triangle.Strip
open Finset
variable {Γ I X : Type*} [Fintype I] [Fintype X]

def tally (T : X → Tri Γ) (i : Fin 3) (x y : Γ) :=
  ∑ t, unit (T t i = x ∧ T t (i+1) = y)

private lemma move_match (e : Equiv.Perm I) (f : I → I → ℕ) :
    (∑ i, f i i) + (∑ i : Moved e, f i.val (e i.val)) =
      (∑ i, f i (e i)) + (∑ i : Moved e, f i.val i.val) := by
  have hh : (∑ i : {i // ¬ e i ≠ i}, f i.val (e i.val)) =
      ∑ i : {i // ¬ e i ≠ i}, f i.val i.val := by
    exact sum_congr rfl fun i _ ↦ by rw [not_not.mp i.property]
  have h₁ := Fintype.sum_subtype_add_sum_subtype (fun i ↦ e i ≠ i) (fun i ↦ f i i)
  have h₂ := Fintype.sum_subtype_add_sum_subtype (fun i ↦ e i ≠ i) (fun i ↦ f i (e i))
  rw [hh] at h₂
  rw [← h₁,← h₂]
  exact (show ∀ a b c : ℕ, a + b + c = c + b + a from fun a b c ↦ by omega) _ _ _

private lemma move_bridge (e : Equiv.Perm I) (he : Function.Involutive e)
    (f : I → Set I → ℕ) :
    (∑ i : Moved e, f (e i.val) {i.val,e i.val}) =
      ∑ i : Moved e, f i.val {i.val,e i.val} := by
  let φ : Equiv.Perm (Moved e) := e.subtypePerm (fun x ↦ by simp)
  refine Fintype.sum_equiv φ _ _ ?_
  intro i
  change f (e i.val) {i.val,e i.val} = f (e i.val) {e i.val,e (e i.val)}
  rw [he i.val,Set.pair_comm]

namespace Walk
variable (W : Walk Γ I) (f : Vertex Γ I → Γ)

abbrev Neg (W : Walk Γ I) := I ⊕ Face W

/-- The four original triangles and the two switch rounds. -/
def negative : W.Neg → Tri Γ
  | .inl i => triple 0 (W.a i) (W.b i) (f (aux 2 i))
  | .inr (.inl i) => triple 0 (f (aux 0 i)) (W.b i) (W.c i)
  | .inr (.inr (.inl i)) => triple 0 (W.a (W.next i)) (f (aux 1 i)) (W.c i)
  | .inr (.inr (.inr (.inl i))) => triple 0 (f (aux 0 i)) (f (aux 1 i)) (f (aux 2 i))
  | .inr (.inr (.inr (.inr (.inl i)))) =>
      triple 0 (f (bridge false W.u i.val)) (f (aux 1 i.val)) (f (aux 2 (W.u i.val)))
  | .inr (.inr (.inr (.inr (.inr i)))) =>
      triple 0 (f (bridge true W.v i.val)) (f (aux 1 i.val)) (f (aux 2 (W.next i.val)))

variable {W f} {R : Graph Γ Γ Γ} {K : ℕ} {q : Γ}

omit [Fintype I] in
lemma on_anchor (h : Set.EqOn f (start q) W.faces.anchor) (j : Fin 3) (x : Γ) :
    f (anchor j x) = x := h (show anchor j x ∈ W.faces.anchor from rfl)

private lemma tr0 (a b c : Γ) : triple 0 a b c 0 = a := rfl
private lemma tr1 (a b c : Γ) : triple 0 a b c 1 = b := rfl
private lemma tr2 (a b c : Γ) : triple 0 a b c 2 = c := rfl

lemma ab (hi : Indexing W R K) (h : Set.EqOn f (start q) W.faces.anchor) (x y : Γ) :
    tally (W.negative f) 0 x y = unit (R.ab x y) + tally (W.faces.targets f) 0 x y := by
  have hf := W.on_anchor h
  rw [← hi.ab]
  simp only [tally,Neg,Face,Fintype.sum_sum_type,negative,tr0,tr1,
    show (0+1 : Fin 3) = 1 from rfl,
    Positive.targets,faces,edge0,edge1,left,center,hf]
  omega

lemma bc (hi : Indexing W R K) (h : Set.EqOn f (start q) W.faces.anchor) (y z : Γ) :
    tally (W.negative f) 1 y z = unit (R.bc y z) + tally (W.faces.targets f) 1 y z := by
  have hf := W.on_anchor h
  have hu := move_match W.u (fun i j ↦ unit (f (aux 1 i) = y ∧ f (aux 2 j) = z))
  have hv := move_match W.v (fun i j ↦ unit (f (aux 1 i) = y ∧ f (aux 2 (W.u j)) = z))
  rw [← hi.bc]
  simp only [tally,Neg,Face,Fintype.sum_sum_type,negative,tr1,tr2,
    show (1+1 : Fin 3) = 2 from rfl,
    Positive.targets,faces,edge1,edge2,center,right,hf,next_apply]
  omega

lemma ca (hi : Indexing W R K) (h : Set.EqOn f (start q) W.faces.anchor) (z x : Γ) :
    tally (W.negative f) 2 z x = unit (R.ca z x) + tally (W.faces.targets f) 2 z x := by
  have hf := W.on_anchor h
  have hu := move_bridge W.u W.fu
    (fun i S ↦ unit (f (aux 2 i) = z ∧ f (.inr (.inr (false,S))) = x))
  have hv := move_bridge W.v W.fv
    (fun i S ↦ unit (f (aux 2 (W.u i)) = z ∧ f (.inr (.inr (true,S))) = x))
  have he := W.next.sum_comp (fun i ↦ unit (f (aux 2 i) = z ∧ W.a i = x))
  simp only [next_apply] at he
  rw [← hi.ca]
  simp only [tally,Neg,Face,Fintype.sum_sum_type,negative,tr2,tr0,
    show (2+1 : Fin 3) = 0 from rfl,
    Positive.targets,faces,edge0,edge2,left,right,hf,next_apply,bridge]
  omega

end Walk
end Rota.Triangle.Strip
