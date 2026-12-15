import Arithmetic.Bases.Exceptional.RotaSmallFreq

/-!
# The unfilled row-column-point graph

The designated points have seats. The remaining edges are the unoccupied
cells and the prescribed row and column incidences of every other point.
-/
noncomputable section
open scoped Classical
namespace Rota.Small
open Triangle

variable {α X ι : Type*} {p : α → X} {c b : α → ι} {n d : ℕ} {T : Set X}

def Seated (T : Set X) (p : α → X) (c b : α → ι) : Prop :=
  ∀ x, p x ∈ T → ∀ y, p y ∈ T → c x = c y → b x = b y → x = y

def filled (T : Set X) (p : α → X) (c b : α → ι) (i j : ι) :=
  ∃ x, p x ∈ T ∧ c x = i ∧ b x = j

def openGraph (T : Set X) (p : α → X) (c b : α → ι) : Graph ι ι (Tᶜ : Set X) :=
  ⟨fun i j ↦ ¬ filled T p c b i j,
    fun j z ↦ z.val ∈ p '' fiber b j,fun z i ↦ z.val ∈ p '' fiber c i⟩

lemma Seated.symm (h : Seated T p c b) : Seated T p b c :=
  fun x hx y hy hb hc ↦ h x hx y hy hc hb

lemma Seats.used (h : Seats p c n) (s : Seated T p c b) (i : ι) :
    {j | filled T p c b i j}.ncard = ((p '' fiber c i) ∩ T).ncard := by
  let U := {x | c x = i ∧ p x ∈ T}
  have hi : Set.InjOn b U :=
    fun x hx y hy e ↦ s x hx.2 y hy.2 (hx.1.trans hy.1.symm) e
  have hp : Set.InjOn p U :=
    fun x hx y hy e ↦ h.uniq x y (hx.1.trans hy.1.symm) e
  have he : b '' U = {j | filled T p c b i j} := by
    ext j
    exact ⟨fun ⟨x,hx,hb⟩ ↦ ⟨x,hx.2,hx.1,hb⟩,fun ⟨x,ht,hc,hb⟩ ↦ ⟨x,⟨hc,ht⟩,hb⟩⟩
  have he' : p '' U = (p '' fiber c i) ∩ T := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx.1,rfl⟩,hx.2⟩
    · rintro ⟨⟨x,hx,rfl⟩,ht⟩
      exact ⟨x,⟨hx,ht⟩,rfl⟩
  rw [← he,← he',Set.ncard_image_of_injOn hi,Set.ncard_image_of_injOn hp]

lemma Seats.point (h : Seats p c n) (z : X) :
    {i | z ∈ p '' fiber c i}.ncard = (fiber p z).ncard := by
  have hi : Set.InjOn c (fiber p z) :=
    fun x hx y hy e ↦ h.uniq x y e ((show p x = z from hx).trans (show p y = z from hy).symm)
  have he : c '' fiber p z = {i | z ∈ p '' fiber c i} := by
    ext i
    exact ⟨fun ⟨x,hx,hc⟩ ↦ ⟨x,hc,hx⟩,fun ⟨x,hc,hx⟩ ↦ ⟨x,hx,hc⟩⟩
  rw [← he,Set.ncard_image_of_injOn hi]

variable [Fintype X] [Fintype ι]

lemma Seats.degree (h : Seats p c n) (s : Seated T p c b) (hι : Fintype.card ι = n)
    (i : ι) : {j | ¬ filled T p c b i j}.ncard =
      {z : (Tᶜ : Set X) | z.val ∈ p '' fiber c i}.ncard := by
  have hi : Set.InjOn p (fiber c i) :=
    fun x hx y hy e ↦ h.uniq x y ((show c x = i from hx).trans (show c y = i from hy).symm) e
  have hu := count_missing (filled T p c b i)
  rw [hι,h.used s] at hu
  have hv := Set.ncard_diff_add_ncard_of_subset
    (show p '' fiber c i ∩ T ⊆ p '' fiber c i from Set.inter_subset_left)
  rw [Set.diff_self_inter,Set.ncard_image_of_injOn hi,h.size] at hv
  have he := Set.ncard_subtype (fun x ↦ x ∈ (Tᶜ : Set X)) (p '' fiber c i)
  change {z : (Tᶜ : Set X) | z.val ∈ p '' fiber c i}.ncard = (p '' fiber c i \ T).ncard at he
  omega

lemma Seats.many (h : Seats p c n) (s : Seated T p c b) (hι : Fintype.card ι = n)
    (ht : T.ncard ≤ d) (i : ι) : n ≤ {j | ¬ filled T p c b i j}.ncard + d := by
  have hu := count_missing (filled T p c b i)
  rw [hι,h.used s] at hu
  have hv := (Set.ncard_le_ncard (show p '' fiber c i ∩ T ⊆ T from Set.inter_subset_right)).trans ht
  omega

lemma balance (hc : Seats p c n) (hb : Seats p b n) (s : Seated T p c b)
    (hι : Fintype.card ι = n) : (openGraph T p c b).Balanced := by
  constructor
  · exact hc.degree s hι
  · intro j
    have he : {i | ¬ filled T p b c j i} = {i | ¬ filled T p c b i j} := by
      ext
      simp only [filled,Set.mem_setOf_eq,and_comm]
    exact (hb.degree s.symm hι j).symm.trans (congrArg Set.ncard he)
  · intro z
    exact (hc.point z.val).trans (hb.point z.val).symm

lemma dense (hc : Seats p c n) (hb : Seats p b n) (s : Seated T p c b)
    (hι : Fintype.card ι = n) (ht : T.ncard ≤ d) (hr : rare n d p ⊆ T) :
    (openGraph T p c b).Dense n d := by
  constructor
  · exact hc.many s hι ht
  · intro j
    have h := hb.many s.symm hι ht j
    rw [hb.degree s.symm hι] at h
    exact h
  · intro z
    have he : n ≤ (fiber p z.val).ncard + d := Nat.le_of_not_gt (fun h ↦ z.property (hr h))
    rw [← hc.point z.val] at he
    exact he

lemma graph_decomp (h : EvenAssertion) (hc : Seats p c n) (hb : Seats p b n)
    (s : Seated (rare n (n/10^9) p) p c b) (hι : Fintype.card ι = n)
    (hm : 10^18*Fintype.card X ≤ (10^18+1)*n)
    (ht : (rare n (n/10^9) p).ncard ≤ n/10^9) :
    (openGraph (rare n (n/10^9) p) p c b).Decomp := by
  let T := rare n (n/10^9) p
  have he := Set.ncard_add_ncard_compl T
  rw [Nat.card_eq_fintype_card] at he
  have hl := hc.support' hι
  change T.ncard ≤ n/10^9 at ht
  refine Graph.near (d := n/10^9) h hι hι ?_ ?_ (by omega)
    (balance hc hb s hι) (dense hc hb s hι ht Set.Subset.rfl)
  · rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    change ((Tᶜ : Set X).ncard ≤ _)
    omega
  · rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    change n ≤ (Tᶜ : Set X).ncard + _
    omega

end Rota.Small
