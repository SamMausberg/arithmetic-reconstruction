import Arithmetic.Bases.RepeatedPoints.RotaFullFrameData

/-!
# Colouring ordinary and prescribed occurrences together

The second component records whether this occurrence needs a prescribed
position. All such occurrences make up one extra palette.
-/
noncomputable section
open Set Function
open scoped Classical
namespace Rota.Full.Freeze.Board
open Balance

variable {β ι : Type*} [Fintype β] [Fintype ι] (D : Board β ι)

def tag (i : ι) (p : β) : β × Bool := (p,decide (p ∈ D.Q i))

lemma tag_inj (i : ι) : Injective (D.tag i) :=
  fun _ _ he ↦ congrArg Prod.fst he

def tagged (i : ι) := D.tag i '' D.T i
def dummy (β : Type*) := {p : β × Bool | p.2 = true}

def pal : Option ι → Set (β × Bool)
  | none => dummy β
  | some i => (fun p ↦ (p,false)) '' D.L i

def target : Option ι → ℕ
  | none => D.h
  | some i => D.t i / 1000

lemma tagged_size (i : ι) : (D.tagged i).ncard = D.b := by
  rw [tagged,ncard_image_of_injOn (D.tag_inj i).injOn,D.ok.sizes]

lemma tagged_freq (x : β × Bool) : freq D.tagged x ≤ freq D.T x.1 := by
  refine ncard_le_ncard ?_
  rintro i ⟨p,hp,rfl⟩
  exact hp

lemma tag_dummy (i : ι) : dummy β ∩ D.tagged i = D.tag i '' D.Q i := by
  ext p
  constructor
  · rintro ⟨hd,q,_,rfl⟩
    exact ⟨q,of_decide_eq_true hd,rfl⟩
  rintro ⟨q,hq,rfl⟩
  exact ⟨decide_eq_true hq,⟨q,D.Q_subset _ hq,rfl⟩⟩

lemma dummy_mass : mass D.tagged (dummy β) ≤ D.b * D.r := by
  unfold mass
  simp_rw [D.tag_dummy,fun i ↦ ncard_image_of_injOn ((D.tag_inj i).injOn (s := D.Q i))]
  exact D.Q_sum

lemma ordinary_mass (i : ι) : 10^6 * mass D.tagged (D.pal (some i)) ≤ D.b * D.t i := by
  have hh (x : β × Bool) (hx : x ∈ D.pal (some i)) : 10^6 * freq D.tagged x ≤ D.b := by
    obtain ⟨p,hp,rfl⟩ := hx
    exact (Nat.mul_le_mul_left _ (D.tagged_freq _)).trans hp.1.2
  have he : (D.pal (some i)).ncard = D.t i :=
    ncard_image_of_injOn (f := fun p ↦ (p,false))
      (fun _ _ _ _ h ↦ congrArg Prod.fst h)
  rw [mass_eq_sum,Finset.mul_sum]
  calc
    _ ≤ ∑ _x ∈ (D.pal (some i)).toFinset, D.b :=
      Finset.sum_le_sum (fun x hx ↦ hh x (mem_toFinset.mp hx))
    _ = _ := by rw [Finset.sum_const,smul_eq_mul,← ncard_eq_toFinset_card',he,Nat.mul_comm]

lemma mean_bound (u) : 2*mass D.tagged (D.pal u) + D.b ≤ D.b * D.target u := by
  cases u with
  | none =>
    change 2*mass D.tagged (dummy β) + D.b ≤ D.b * D.h
    calc
      _ ≤ 2*(D.b * D.r) + D.b := Nat.add_le_add_right
        (Nat.mul_le_mul_left _ D.dummy_mass) _
      _ = D.b * (2*D.r+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ D.scale.buffer_mean
  | some i => exact D.scale.mean (D.t_min i) (D.ordinary_mass i)

lemma target_bound (u) : D.target u ≤ D.b := by
  cases u with
  | none => exact Nat.div_le_self _ _
  | some i => exact (Nat.div_le_self _ _).trans (D.t_le i)

lemma target_large (u) : Fintype.card (Option ι) * D.b^2 < 2^(D.target u) := by
  rw [Fintype.card_option,D.ok.rows]
  cases u with
  | none => exact D.scale.allowance_budget
  | some i => exact D.scale.allowance_palette (D.t_min i)

theorem tagged_balance :
    ∃ Z : ι → Fin D.b → β × Bool, Proper D.tagged Z ∧
      ∀ u c, (D.pal u ∩ strip Z c).ncard < 2 * D.target u :=
  balance D.tagged_size (fun x ↦ (D.tagged_freq x).trans (D.ok.bound _))
    D.pal D.target D.target_bound D.mean_bound D.target_large

end Rota.Full.Freeze.Board
