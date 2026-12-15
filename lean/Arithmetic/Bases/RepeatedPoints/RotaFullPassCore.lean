import Arithmetic.Bases.RepeatedPoints.RotaFullPassBounds

/-! First random choice. Fix the claims, keeping enough unclaimed occurrences
compatible with every pair of passive blocks in each row. -/
noncomputable section
open scoped Classical
namespace Rota.Full.Pass
open Set Girth

variable {β ι : Type*} [Fintype β] [Fintype ι]
  {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}
  {X : Config M B n d L h k m} {Y : Template X} {Z : Action β ι L h}


lemma option_count {α Ω : Type*} [Fintype α] [Fintype Ω]
    (S : Set α) (f : α → Option Ω) :
    {p ∈ S | f p = none}.ncard + ∑ s, {p ∈ S | f p = some s}.ncard = S.ncard := by
  have he := Finset.sum_fiberwise S.toFinset f (fun _ ↦ (1:ℕ))
  rw [Fintype.sum_option] at he
  simp only [Finset.sum_filter] at he
  simpa only [card_sum_prop,Finset.sum_const,smul_eq_mul,mul_one,
    ← Set.ncard_eq_toFinset_card'] using he

lemma option_count' {α Ω : Type*} [Fintype α] [Fintype Ω]
    (S : Set α) (f : α → Option Ω) (hs : ∀ p s, f p = some s → p ∈ S) :
    {p ∈ S | f p = none}.ncard + ∑ s, {p | f p = some s}.ncard = S.ncard := by
  have he (s : Ω) : {p ∈ S | f p = some s} = {p | f p = some s} := by
    ext p
    exact ⟨fun h ↦ h.2,fun h ↦ ⟨hs p s h,h⟩⟩
  simpa only [he] using option_count S f

lemma bit_total {α : Type*} [Fintype α] (P : α → Prop) :
    ∑ i, bit (P i) = ({i | P i}.ncard:ℝ) := by
  simpa using bit_sum (univ : Set α) P

abbrev Draw (β ι : Type*) (L h : ℕ) := β → ι → Option (Block L h)

/-- Unclaimed labels in a row. -/
def free (B : ι → Set β) (Z : Action β ι L h) (g : Draw β ι L h) (i : ι) :=
  {p ∈ remainder B Z i | g p i = none}

def claim (g : Draw β ι L h) (i : ι) (s : Block L h) := {p | g p i = some s}

def joint (X : Config M B n d L h k m) (Y : Template X) (Z : Action β ι L h)
    (i : ι) (s t : Block L h) :=
  {p ∈ remainder B Z i | flexible X Y.S p s ∧ flexible X Y.S p t}

def offer (D : Delivery X Y Z) (i : ι) (s : Block L h) (p : β)
    (f : ι → Option (Block L h)) : ℝ :=
  bit (f i = some s) + bit (f i = none) * D.f i p s

lemma offer_range (D : Delivery X Y Z) (i : ι) (s : Block L h) (p : β)
    (f : ι → Option (Block L h)) : 0 ≤ offer D i s p f ∧ offer D i s p f ≤ 1 := by
  unfold offer
  by_cases hi : f i = none
  · simp only [hi,reduceCtorEq,bit_of_false,not_false_eq_true,bit_of_true,
      zero_add,one_mul]
    by_cases h : p ∈ remainder B Z i ∧ s ∈ X.passive i ∧ flexible X Y.S p s
    · have ha := D.range i p h.1 s h.2.1 h.2.2
      exact ⟨le_trans (by positivity) ha.1,ha.2.trans (Bounds.unit X.par)⟩
    simp [D.none i p s h]
  rw [bit_of_false hi,zero_mul,add_zero]
  exact ⟨bit_nonneg _,bit_le_one _⟩

lemma offer_mean (D : Delivery X Y Z) (i : ι) (s : Block L h) (p : β) :
    (D.law p).avg (offer D i s p) =
      (D.law p).prob (fun g ↦ g i = some s) +
        (D.law p).prob (fun g ↦ g i = none) * D.f i p s := by
  unfold offer Law.prob
  rw [Law.avg_add,Law.avg_mul_const]

structure First (D : Delivery X Y Z) (g : Draw β ι L h) : Prop where
  pos : ∀ p, 0 < (D.law p).mass (g p)
  close : ∀ i, ∀ s ∈ X.passive i,
    |(X.size s:ℝ) - ∑ p ∈ (remainder B Z i).toFinset, offer D i s p (g p)| ≤
      epsilon k L * floorMass n L
  available : ∀ i s t, floorMass n L ≤
    ({p ∈ joint X Y Z i s t | g p i = none}.ncard:ℝ)


theorem first (H : Special X Y Z) (D : Delivery X Y Z) :
    ∃ g, First D g := by
  have hι : Fintype.card ι ≤ n^1 := by rw [X.input.rows,pow_one]
  have hb : Fintype.card (Block L h) ≤ n^1 := by rw [pow_one]; exact X.par.card_block_le
  have hr (i : ι) : (remainder B Z i).ncard ≤ n :=
    (Set.ncard_le_ncard (show remainder B Z i ⊆ B i from fun _ h ↦ h.1)).trans_eq
      (X.input.sizes i)
  have ha := Often.test X.par D.law
    (fun e : ι × Block L h ↦ remainder B Z e.1)
    (fun e p ↦ offer D e.1 e.2 p)
    ((card_prod_small hι hb).trans (Nat.pow_le_pow_right X.par.npos (by decide)))
    (fun e ↦ hr e.1) (fun e p _ ↦ offer_range D e.1 e.2 p)
  have hc := Often.count X.par D.law
    (fun e : ι × Block L h × Block L h ↦ joint X Y Z e.1 e.2.1 e.2.2)
    (fun e _ f ↦ f e.1 = none)
    ((card_prod_small hι (card_prod_small hb hb)).trans
      (Nat.pow_le_pow_right X.par.npos (by decide)))
    (fun e ↦ (Set.ncard_le_ncard (t:=remainder B Z e.1) (fun _ h ↦ h.1)).trans (hr e.1))
  obtain ⟨g,hg,hA,hC⟩ := (ha.pair hc).pick (by have := X.par.nbig; omega)
  refine ⟨g,indep_mass_pos D.law g hg,?_,?_⟩
  · intro i s hs
    have ht := hA (i,s)
    simp only [offer_mean] at ht
    rw [abs_sub_comm] at ht
    exact le_trans (abs_sub_le _ _ _)
      ((add_le_add (D.mean i s hs) ht).trans (Bounds.error X.par))
  intro i s t
  let U := joint X Y Z i s t
  have hh := (abs_le.mp (hC (i,s,t))).1
  have hh' : ∑ p ∈ U.toFinset, (D.law p).prob (fun f ↦ f i = none) ≤
      ({p ∈ U | g p i = none}.ncard:ℝ) + n / (k:ℝ)^10 := by
    exact (le_sub_comm.mp hh).trans_eq (by ring)
  have hw : (n:ℝ) ≤ L^6 * (U.ncard:ℝ) := by
    exact_mod_cast (show n ≤ L^6 * U.ncard from H.pair i s t)
  refine Bounds.enough X.par hw (le_trans ?_ hh')
  rw [← real_size, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  have hp' : p ∈ U := mem_toFinset.mp hp
  rw [one_mul]
  exact D.room i p hp'.1 hp'.2.1.1

namespace First

variable {D : Delivery X Y Z} {g : Draw β ι L h} (F : First D g)
include F

lemma took {i : ι} {p : β} {s : Block L h} (ha : g p i = some s) :
    p ∈ remainder B Z i ∧ s ∈ X.passive i ∧ ¬ flexible X Y.S p s :=
  D.assigned p (g p) (F.pos p) i s ha

lemma missed {i : ι} {p : β} (hp : p ∈ free B Z g i) : X.smallPoint p :=
  D.missing p (g p) (F.pos p) i hp.1 hp.2

lemma count {p : β} (hp : p ∉ X.W) (s : Block L h) :
    {i | g p i = some s}.ncard = Y.q p s := by
  rw [D.count p (g p) (F.pos p),if_neg hp]

lemma none_claim {i : ι} {s : Block L h} (hs : s ∉ X.passive i) : claim g i s = ∅ :=
  Set.eq_empty_of_forall_notMem (fun _ h ↦ hs (F.took h).2.1)

lemma remaining (i : ι) :
    (free B Z g i).ncard + ∑ s, (claim g i s).ncard = (remainder B Z i).ncard :=
  option_count' (remainder B Z i) (fun p ↦ g p i) (fun _ _ ha ↦ (F.took ha).1)

lemma occurrences (p : β) :
    (L:ℝ)^2 * ({i | p ∈ free B Z g i}.ncard:ℝ) ≤ 3*n := by
  by_cases hu : X.smallPoint p
  · have he := option_count' {i | p ∈ B i} (g p) (fun _ _ ha ↦ (F.took ha).1.1)
    simp_rw [F.count hu.2] at he
    have hi : {i | p ∈ free B Z g i} ⊆ {i ∈ {i | p ∈ B i} | g p i = none} :=
      fun _ h ↦ ⟨h.1.1,h.2⟩
    have hh : ({i | p ∈ free B Z g i}.ncard:ℝ) + ∑ s, (Y.q p s:ℝ) ≤ freq B p := by
      exact_mod_cast (Nat.add_le_add_right (Set.ncard_le_ncard hi) _).trans_eq he
    exact le_trans (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr hh) (sq_nonneg _))
      (Y.plenty p hu.2 hu.1)
  have he : {i | p ∈ free B Z g i} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h ↦ hu (F.missed h)
  rw [he,Set.ncard_empty,Nat.cast_zero,mul_zero]
  positivity

end First
end Rota.Full.Pass
