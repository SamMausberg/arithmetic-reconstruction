import Arithmetic.Readers.StorageTriples

/-!
Lifting a relative observation inside a subspace to global measurements.
This is also used for the final private blocks.
-/
noncomputable section
open scoped Classical
namespace ExactStorage

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def Serve (S : Bank K V) (A G L : Submodule K V) : Prop :=
  ∀ x ∈ G, ReadAt S A x → x ∈ L

variable {A B D E H G P Q R X Y Z : Submodule K V} {S : Bank K V}

lemma Serve.weaken (h : Serve S B G P) (lo : A ≤ B) : Serve S A G P :=
  fun x hx hr => h x hx (hr.weaken lo)

lemma Serve.finish (a : DeepServe S A H) (p : Serve S A H P) (q : Serve S A H Q)
    (r : Serve S A H R) (e : Serve S A (P ⊓ Q ⊓ R) A) : Detect S ⊤ A := by
  intro x _ hx
  obtain ⟨y,hy,t,ht,rfl⟩ := Submodule.mem_sup.mp (a x hx)
  have tr : ReadAt S A t := by simpa using hx.sub hy
  exact A.add_mem hy (e t ⟨⟨p t ht tr,q t ht tr⟩,r t ht tr⟩ tr)

variable [FiniteDimensional K V]

lemma store_relative (lo : G ⊓ A ≤ P) (hi : P ≤ G) :
    CanStore (rd G - rd P) (fun S => Serve S A G P) := by
  have meet : (P ⊔ A) ⊓ G = P := by
    rw [sup_inf_assoc_of_le A hi,inf_comm A G,sup_eq_left.mpr lo]
  have d := CanStore.step (show P ⊔ A ≤ G ⊔ A from sup_le_sup_right hi _)
  apply d.rearrange
  · have p := rd_modular (P ⊔ A) G
    have q := rd_modular G A
    rw [meet, show P ⊔ A ⊔ G = G ⊔ A by order] at p
    linarith only [p,q]
  · intro S h x hx r
    apply meet.le
    exact ⟨h x ((show G ≤ G ⊔ A from le_sup_left) hx) (r.weaken le_sup_right),hx⟩

lemma Retained.store (h : Retained H A B P) :
    CanStore (rd H - rd P) (fun S => Serve S A H P ∧ Serve S B H P) := by
  have u := store_relative (A:=A ⊔ B) h.1 h.2
  exact u.rearrange le_rfl (fun S hS => ⟨hS.weaken le_sup_left,hS.weaken le_sup_right⟩)

omit [FiniteDimensional K V] in
lemma Retained.core (h : Retained H A B P) : H ⊓ A ≤ P :=
  (inf_le_inf_left H le_sup_left).trans h.1

def lastCost (H A B D E P Q R : Submodule K V) :=
  rest A B D E - ((rd H - rd P) + (rd H - rd Q) + (rd H - rd R))

lemma store_last (h : H = deep A B D E)
    (p : Retained H A B P) (q : Retained H A D Q) (r : Retained H A E R)
    (z : gap H P Q R = 0) :
    CanStore (lastCost H A B D E P Q R) (fun S => Serve S A (P ⊓ Q ⊓ R) A) := by
  have hi : P ⊓ Q ⊓ R ≤ H := inf_le_right.trans r.2
  have lo := le_inf (le_inf p.core q.core) r.core
  have u := store_relative (inf_le_inf_right A hi) lo
  apply u.rearrange
  · have v := rd_modular H A
    rw [sup_comm H A, show A ⊔ H = near A B D E by rw [h,near_join_deep]] at v
    unfold gap at z
    unfold lastCost rest
    linarith only [z,v]
  · intro S k x hx hr
    exact (k x hx hr).2

end ExactStorage
end
