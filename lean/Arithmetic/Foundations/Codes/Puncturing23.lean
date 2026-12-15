import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-!
# When puncturing produces a Gabidulin code

The incidence bound in §1.  We formulate it for a rank function on the
actual lattice of subspaces over a finite field.  The application in the
paper uses the rank of the restriction of the sum with a Frobenius
conjugate.  The identification of its exceptional spaces with Gabidulin
puncturings uses the external Horlemann-Trautmann–Marshall criterion.
-/

noncomputable section
open Module Submodule Finset
open scoped Classical

namespace Puncturing23

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [Fintype K] [Fintype V]

local instance : Fintype (Submodule K V) :=
  Fintype.ofInjective (fun U => (U : Set V)) SetLike.coe_injective

/-- The Grassmannian as a finite set. -/
def level (n : ℕ) : Finset (Submodule K V) :=
  univ.filter (fun P => finrank K P = n)

omit [Fintype K] in
@[simp] theorem mem_level {n : ℕ} {P : Submodule K V} :
    P ∈ level n ↔ finrank K P = n := by
  simp [level]

/-- The base-field subspaces with minimum possible rank above the threshold. -/
def exceptional (r : Submodule K V → ℕ) (a n : ℕ) : Finset (Submodule K V) :=
  (level n).filter (fun P => r P = a)

private lemma vectors (P : Submodule K V) :
    (univ.filter (fun x => x ∈ P)).card = Fintype.card K ^ finrank K P := by
  rw [← Fintype.card_subtype]
  exact Module.card_eq_pow_finrank (K := K) (V := P)

private lemma outside (P : Submodule K V) :
    (univ.filter (fun x => x ∉ P)).card =
      Fintype.card K ^ finrank K V - Fintype.card K ^ finrank K P := by
  have h := filter_card_add_filter_neg_card_eq_card (s := univ) (fun x => x ∈ P)
  rw [vectors, card_univ, Module.card_eq_pow_finrank (K := K) (V := V)] at h
  omega

private lemma difference (P U : Submodule K V) (h : P ≤ U) :
    (univ.filter (fun x => x ∉ P ∧ x ∈ U)).card =
      Fintype.card K ^ finrank K U - Fintype.card K ^ finrank K P := by
  have hf := filter_card_add_filter_neg_card_eq_card
    (s := univ.filter (fun x => x ∈ U)) (fun x => x ∈ P)
  have h₁ : (univ.filter (fun x => x ∈ U)).filter (fun x => x ∈ P) =
      univ.filter (fun x => x ∈ P) := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact and_iff_right_of_imp (fun hx => h hx)
  have h₂ : (univ.filter (fun x => x ∈ U)).filter (fun x => x ∉ P) =
      univ.filter (fun x => x ∉ P ∧ x ∈ U) := by
    ext x
    simp [and_comm]
  rw [h₁, h₂, vectors, vectors] at hf
  omega

/-- Each hyperplane is the kernel of exactly q − 1 nonzero forms. -/
private lemma count_hyperplanes (U : Submodule K V) (n : ℕ) (hu : finrank K U = n + 1) :
    ((level n).filter (fun P => P ≤ U)).card * (Fintype.card K - 1) =
      Fintype.card K ^ (n+1) - 1 := by
  letI : Fintype (Module.Dual K U) := Fintype.ofInjective (fun f => (f : U → K)) DFunLike.coe_injective
  let A := (level n).filter (fun P => P ≤ U)
  let B := (univ : Finset (Module.Dual K U)).filter (fun f => f ≠ 0)
  let kernel := fun f : Module.Dual K U => (LinearMap.ker f).map U.subtype
  have hdim (f : Module.Dual K U) (hf : f ≠ 0) : finrank K (kernel f) = n := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hf
    rw [hu] at h
    unfold kernel
    rw [Submodule.finrank_map_subtype_eq]
    omega
  have hmap : Set.MapsTo kernel (B : Set _) (A : Set _) := by
    intro f hf
    exact mem_filter.mpr ⟨mem_level.mpr (hdim f (mem_filter.mp hf).2),
      Submodule.map_subtype_le U _⟩
  have hfiber (P : Submodule K V) (hp : P ∈ A) :
      (B.filter (fun f => kernel f = P)).card = Fintype.card K - 1 := by
    obtain ⟨hpn, hpu⟩ := mem_filter.mp hp
    replace hpn := mem_level.mp hpn
    let W := P.comap U.subtype
    have hw : W.map U.subtype = P := by
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr hpu]
    have hd : finrank K W = n := by
      rw [← Submodule.finrank_map_subtype_eq U W, hw, hpn]
    have ha := Subspace.finrank_add_finrank_dualAnnihilator_eq W
    rw [hd, hu] at ha
    have ha1 : finrank K W.dualAnnihilator = 1 := by omega
    have heq : B.filter (fun f => kernel f = P) =
        (univ.filter (fun f => f ∈ W.dualAnnihilator)).erase 0 := by
      ext f
      simp only [B, mem_filter, mem_univ, true_and, mem_erase, Submodule.mem_dualAnnihilator]
      refine and_congr_right fun hf => ⟨?_, ?_⟩
      · intro h
        have h' : LinearMap.ker f = W := Submodule.map_injective_of_injective
          U.subtype_injective (h.trans hw.symm)
        intro x hx
        exact LinearMap.mem_ker.mp (h'.symm ▸ hx)
      · intro h
        have hle : W ≤ LinearMap.ker f := by
          intro x hx
          exact LinearMap.mem_ker.mpr (h x hx)
        apply Eq.symm
        apply Submodule.eq_of_le_of_finrank_le
        · exact hw ▸ Submodule.map_mono (f := U.subtype) hle
        · rw [hpn, hdim f hf]
    rw [heq, card_erase_of_mem (by simp), vectors, ha1, pow_one]
  have hdual : B.card = Fintype.card K ^ (n+1) - 1 := by
    have heq : B = univ.erase 0 := by ext f; simp [B]
    rw [heq, card_erase_of_mem (mem_univ _), card_univ, Module.card_eq_pow_finrank (K := K) (V := Module.Dual K U),
      Subspace.dual_finrank_eq, hu]
  change A.card * (Fintype.card K - 1) = _
  rw [← hdual, card_eq_sum_card_fiberwise hmap, sum_congr rfl hfiber, sum_const, smul_eq_mul]

omit [Fintype K] in
private lemma adjoin_dim {x : V} {P : Submodule K V} (hx : x ∉ P) :
    finrank K ↥(P ⊔ span K {x}) = finrank K P + 1 := by
  have ht : P < P ⊔ span K {x} := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro he
    exact hx ((span_singleton_le_iff_mem x P).mp
      (show span K {x} ≤ P by exact he ▸ (le_sup_right (a := P) (b := span K {x}))))
  have h₁ := finrank_lt_finrank_of_lt ht
  have h₂ := finrank_sup_add_finrank_inf_eq P (span K {x})
  rw [finrank_span_singleton (show x ≠ 0 by rintro rfl; exact hx P.zero_mem)] at h₂
  omega

/-- Count the extensions outside a prescribed flat by appending one vector. -/
private lemma count_extensions (P F : Submodule K V) (n : ℕ) (hp : finrank K P = n)
    (hpf : P ≤ F) :
    ((level (n+1)).filter (fun U => P ≤ U ∧ ¬ U ≤ F)).card *
      (Fintype.card K ^ (n+1) - Fintype.card K ^ n) =
      Fintype.card K ^ finrank K V - Fintype.card K ^ finrank K F := by
  let A := (level (n+1)).filter (fun U => P ≤ U ∧ ¬ U ≤ F)
  let B := univ.filter (fun x => x ∉ F)
  let adjoin := fun x => P ⊔ span K {x}
  have hdim (x : V) (hx : x ∉ P) : finrank K (adjoin x) = n+1 :=
    (adjoin_dim hx).trans (congrArg (· + 1) hp)
  have hmap : Set.MapsTo adjoin (B : Set V) (A : Set _) := by
    intro x hx
    have h : x ∉ F := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_level.mpr (hdim x (fun hx' => h (hpf hx'))), le_sup_left,
      fun hle => h (hle (mem_sup_right (mem_span_singleton_self _)))⟩
  have hfiber (U : Submodule K V) (hu : U ∈ A) :
      (B.filter (fun x => adjoin x = U)).card =
        Fintype.card K ^ (n+1) - Fintype.card K ^ n := by
    obtain ⟨hu', hpu, huf⟩ := mem_filter.mp hu
    replace hu' := mem_level.mp hu'
    have heq : B.filter (fun x => adjoin x = U) =
        univ.filter (fun x => x ∉ P ∧ x ∈ U) := by
      ext x
      simp only [B, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hx, rfl⟩
        exact ⟨fun hx' => hx (hpf hx'), mem_sup_right (mem_span_singleton_self _)⟩
      · rintro ⟨hx, hxu⟩
        have he : adjoin x = U :=
          eq_of_le_of_finrank_le (sup_le hpu ((span_singleton_le_iff_mem x U).mpr hxu))
            (by rw [hdim x hx, hu'])
        exact ⟨fun hxf => huf (he ▸ sup_le hpf ((span_singleton_le_iff_mem x F).mpr hxf)), he⟩
    rw [heq, difference P U hpu, hu', hp]
  have hb := outside F
  change B.card = _ at hb
  rw [card_eq_sum_card_fiberwise hmap, sum_congr rfl hfiber, sum_const, smul_eq_mul] at hb
  exact hb

/- Submodularity forces two exceptional hyperplanes to have exceptional sum. -/
omit [Fintype K] in
private lemma at_most_one {r : Submodule K V → ℕ} {a n : ℕ}
    (hsub : ∀ P Q, r (P ⊔ Q) + r (P ⊓ Q) ≤ r P + r Q)
    (hmin : ∀ P : Submodule K V, a ≤ finrank K P → a ≤ r P) (han : a < n)
    {U : Submodule K V} (hu : finrank K U = n+1) (hb : r U ≠ a) :
    ((exceptional r a n).filter (fun P => P ≤ U)).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro P hp Q hq
  obtain ⟨hp', hpu⟩ := mem_filter.mp hp
  obtain ⟨hq', hqu⟩ := mem_filter.mp hq
  obtain ⟨hp'', hrp⟩ := mem_filter.mp hp'
  obtain ⟨hq'', hrq⟩ := mem_filter.mp hq'
  replace hp'' := mem_level.mp hp''
  replace hq'' := mem_level.mp hq''
  by_contra hne
  have hlt : P < P ⊔ Q := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro he
    have hqp : Q ≤ P := he ▸ (le_sup_right (a := P) (b := Q))
    exact hne (eq_of_le_of_finrank_le hqp (by omega)).symm
  have hdim := finrank_lt_finrank_of_lt hlt
  have heq : P ⊔ Q = U := eq_of_le_of_finrank_le (sup_le hpu hqu) (by omega)
  have hi := finrank_sup_add_finrank_inf_eq P Q
  have hr := hsub P Q
  rw [heq] at hi hr
  have ha := hmin (P ⊓ Q) (by omega)
  have hb' := hmin U (by omega)
  omega

omit [Fintype K] in
private lemma largest_flat {r : Submodule K V → ℕ} {a : ℕ}
    (hsub : ∀ P Q, r (P ⊔ Q) + r (P ⊓ Q) ≤ r P + r Q)
    (hmin : ∀ P : Submodule K V, a ≤ finrank K P → a ≤ r P)
    {P : Submodule K V} (hp : a ≤ finrank K P) (hr : r P = a) :
    ∃ F, P ≤ F ∧ r F = a ∧ ∀ U, P ≤ U → r U = a → U ≤ F := by
  let S := univ.filter (fun U => P ≤ U ∧ r U = a)
  obtain ⟨F, hf, hmax⟩ := exists_max_image S (fun U => finrank K U)
    ⟨P, mem_filter.mpr ⟨mem_univ _, le_rfl, hr⟩⟩
  obtain ⟨_, hpf, hrf⟩ := mem_filter.mp hf
  refine ⟨F, hpf, hrf, ?_⟩
  intro U hpu hru
  have hi := hmin (F ⊓ U) (hp.trans (finrank_mono (le_inf hpf hpu)))
  have hs := hmin (F ⊔ U) (hp.trans (finrank_mono (hpf.trans le_sup_left)))
  have h := hsub F U
  have hmem : F ⊔ U ∈ S := mem_filter.mpr ⟨mem_univ _, hpf.trans le_sup_left, by omega⟩
  have he := eq_of_le_of_finrank_le le_sup_left (hmax _ hmem)
  exact he ▸ (le_sup_right (a := F) (b := U))

omit [Fintype K] [Fintype V] in
private lemma flags (A B : Finset (Submodule K V)) :
    ∑ P ∈ A, (B.filter (fun U => P ≤ U)).card =
      ∑ U ∈ B, (A.filter (fun P => P ≤ U)).card := by
  simp only [Finset.card_filter]
  exact sum_comm

/-- Remove the two flag multiplicities. All counts are natural numbers. -/
private lemma cancel_flags {q N n g b : ℕ} (hq : 1 < q) (hn : n ≤ N) (hnp : 0 < n)
    (h : g * (q^N - q^(N-1)) * (q^(n+1) - q) ≤ b * (q^N - q^n) * (q-1)) :
    g * (q^N - 1) ≤ (g+b) * (q^(N-n) - 1) := by
  have hQN : q^N = q^(N-1) * q := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hQR : q^N = q^(N-n) * q^n := by rw [← pow_add, Nat.sub_add_cancel hn]
  have hq1 : 0 < q-1 := by omega
  have hqr : 0 < q^n := pow_pos (by omega) n
  have h₁ : (q^N - q^(N-1)) = q^(N-1) * (q - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← hQN]
  have h₂ : q^(n+1) - q = (q^n - 1) * q := by
    rw [Nat.mul_sub_right_distrib, one_mul, pow_succ]
  rw [h₁, h₂] at h
  have h' : g * q^N * (q^n - 1) ≤ b * (q^N - q^n) := by
    apply Nat.le_of_mul_le_mul_right _ hq1
    calc
      _ = g * (q^(N-1) * (q-1)) * ((q^n-1) * q) := by rw [hQN]; ring
      _ ≤ _ := h
  apply Nat.le_of_mul_le_mul_right _ hqr
  have hq0 : 0 < q := by omega
  have hRN := Nat.pow_le_pow_right hq0 hn
  have hQ := pow_pos hq0 N
  have hT := pow_pos hq0 (N-n)
  zify [hqr, hRN, hQ, hT] at h' hQR ⊢
  nlinarith only [h', congrArg (fun t : ℤ => (g+b : ℤ) * t) hQR]

/-- The sharp probability bound, with denominators cleared.

Take a = k+1 for a code of dimension k. A full-rank puncturing chooses a
uniform point of the level n Grassmannian. -/
theorem exceptional_probability_bound (r : Submodule K V → ℕ) {a n : ℕ}
    (hsub : ∀ P Q, r (P ⊔ Q) + r (P ⊓ Q) ≤ r P + r Q)
    (hmin : ∀ P : Submodule K V, a ≤ finrank K P → a ≤ r P)
    (hb : r ⊤ ≠ a) (han : a < n) (hn : n ≤ finrank K V) :
    (exceptional r a n).card * (Fintype.card K ^ finrank K V - 1) ≤
      (level (K := K) (V := V) n).card * (Fintype.card K ^ (finrank K V - n) - 1) := by
  let q := Fintype.card K
  let N := finrank K V
  let G := exceptional r a n
  let B := (level n).filter (fun P => r P ≠ a)
  let H := (level (n+1)).filter (fun U => r U ≠ a)
  let D := q^(n+1) - q^n
  have hq : 1 < q := Fintype.one_lt_card
  have hd : 0 < D := Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hq (Nat.lt_succ_self n))
  -- Each exceptional space has many extensions outside its largest flat.
  have hgood (P : Submodule K V) (hp : P ∈ G) :
      q^N - q^(N-1) ≤ (H.filter (fun U => P ≤ U)).card * D := by
    obtain ⟨hp', hpr⟩ := mem_filter.mp hp
    replace hp' := mem_level.mp hp'
    obtain ⟨F, hpf, hrf, hmax⟩ := largest_flat hsub hmin (P := P) (by omega) hpr
    have hl : F < ⊤ := lt_top_iff_ne_top.mpr (by rintro rfl; exact hb hrf)
    have hlt := finrank_lt_finrank_of_lt hl
    rw [finrank_top] at hlt
    have hle : q ^ finrank K F ≤ q^(N-1) :=
      Nat.pow_le_pow_right (by omega) (by unfold N; omega)
    have hinc : (level (n+1)).filter (fun U => P ≤ U ∧ ¬ U ≤ F) ⊆
        H.filter (fun U => P ≤ U) := by
      intro U hu
      obtain ⟨hu', hpu, huf⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu', fun hr => huf (hmax U hpu hr)⟩, hpu⟩
    calc
      _ ≤ q^N - q ^ finrank K F := Nat.sub_le_sub_left hle _
      _ = _ := (count_extensions P F n hp' hpf).symm
      _ ≤ _ := Nat.mul_le_mul_right D (card_le_card hinc)
  have hbad (P : Submodule K V) (hp : P ∈ B) :
      (H.filter (fun U => P ≤ U)).card * D ≤ q^N - q^n := by
    have hp' := mem_level.mp (mem_filter.mp hp).1
    have hinc : H.filter (fun U => P ≤ U) ⊆
        (level (n+1)).filter (fun U => P ≤ U ∧ ¬ U ≤ P) := by
      intro U hu
      obtain ⟨hu', hpu⟩ := mem_filter.mp hu
      have hum := (mem_filter.mp hu').1
      have hdim := mem_level.mp hum
      exact mem_filter.mpr ⟨hum, hpu, fun h => by have := finrank_mono h; omega⟩
    have he := count_extensions P P n hp' le_rfl
    rw [hp'] at he
    exact (Nat.mul_le_mul_right D (card_le_card hinc)).trans_eq he
  -- In every nonexceptional extension at most one hyperplane is exceptional.
  have hratio (U : Submodule K V) (hu : U ∈ H) :
      (G.filter (fun P => P ≤ U)).card * (q^(n+1)-q) ≤
        (B.filter (fun P => P ≤ U)).card * (q-1) := by
    obtain ⟨hu', hr⟩ := mem_filter.mp hu
    replace hu' := mem_level.mp hu'
    have h1 : (G.filter (fun P => P ≤ U)).card ≤ 1 := at_most_one hsub hmin han hu' hr
    have h2 : (G.filter (fun P => P ≤ U)).card + (B.filter (fun P => P ≤ U)).card =
        ((level n).filter (fun P => P ≤ U)).card := by
      simpa only [G, exceptional, B, ne_eq, Finset.filter_filter, and_comm] using
        (filter_card_add_filter_neg_card_eq_card (s := (level n).filter (fun P => P ≤ U))
          (fun P => r P = a))
    have h3 := count_hyperplanes U n hu'
    rw [← h2, add_mul] at h3
    change _ * (q-1) + _ * (q-1) = q^(n+1)-1 at h3
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0|h0
    · rw [h0, zero_mul]; exact Nat.zero_le _
    · rw [h0, one_mul] at h3 ⊢
      omega
  have hG := sum_le_sum hgood
  have hB := sum_le_sum hbad
  have hR := sum_le_sum hratio
  rw [sum_const, smul_eq_mul, ← Finset.sum_mul, flags] at hG
  rw [sum_const, smul_eq_mul, ← Finset.sum_mul, flags] at hB
  rw [← Finset.sum_mul, ← Finset.sum_mul] at hR
  have htotal : G.card + B.card = (level (K := K) (V := V) n).card :=
    filter_card_add_filter_neg_card_eq_card (fun P => r P = a)
  rw [← htotal]
  apply cancel_flags hq hn (by omega)
  calc
    _ ≤ _ := Nat.mul_le_mul_right _ hG
    _ = _ := mul_right_comm _ D _
    _ ≤ _ := Nat.mul_le_mul_right D hR
    _ = _ := mul_right_comm _ (q-1) _
    _ ≤ _ := Nat.mul_le_mul_right _ hB

section Evaluation

variable (E : Type*) [Field E]
variable {T : Type*} [AddCommGroup T] [Module K T] [Module E T]

/-- Evaluate a matrix on base-field vectors, then span over the extension. -/
def extendedImage (B : V →ₗ[K] T) (P : Submodule K V) : Submodule E T :=
  Submodule.span E (B '' (P : Set V))

omit [Fintype K] [Fintype V] in
private lemma extendedImage_mono (B : V →ₗ[K] T) :
    Monotone (extendedImage E B) := by
  intro P Q hp
  exact Submodule.span_mono (Set.image_mono hp)

omit [Fintype K] [Fintype V] in
private lemma extendedImage_sup (B : V →ₗ[K] T) (P Q : Submodule K V) :
    extendedImage E B (P ⊔ Q) = extendedImage E B P ⊔ extendedImage E B Q := by
  refine le_antisymm ?_ (sup_le (extendedImage_mono E B le_sup_left)
    (extendedImage_mono E B le_sup_right))
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.mem_sup.mpr
    ⟨B u, Submodule.subset_span ⟨u, hu, rfl⟩, B v, Submodule.subset_span ⟨v, hv, rfl⟩, rfl⟩

variable [FiniteDimensional E T]

def projectedRank (B : V →ₗ[K] T) (P : Submodule K V) : ℕ :=
  finrank E (extendedImage E B P)

omit [Fintype K] [Fintype V] in
/-- The projection inequality from the proof of Theorem 11.12 in the
numbered series. Sums commute with projection. An intersection can grow. -/
theorem projectedRank_submodular (B : V →ₗ[K] T) (P Q : Submodule K V) :
    projectedRank E B (P ⊔ Q) + projectedRank E B (P ⊓ Q) ≤
      projectedRank E B P + projectedRank E B Q := by
  have hi : extendedImage E B (P ⊓ Q) ≤ extendedImage E B P ⊓ extendedImage E B Q :=
    le_inf (extendedImage_mono E B inf_le_left) (extendedImage_mono E B inf_le_right)
  unfold projectedRank
  rw [extendedImage_sup, ← finrank_sup_add_finrank_inf_eq
    (extendedImage E B P) (extendedImage E B Q)]
  exact Nat.add_le_add_left (finrank_mono hi) _

/-- Apply the incidence bound to an actual evaluation map. In the paper
B stacks a generator and its Frobenius conjugate. The two rank assumptions
are supplied by the MRD property and the fixed-step Gabidulin criterion. -/
theorem projectedRank_bound (B : V →ₗ[K] T) {k n : ℕ}
    (hmin : ∀ P : Submodule K V, k+1 ≤ finrank K P → k+1 ≤ projectedRank E B P)
    (hb : projectedRank E B ⊤ ≠ k+1) (hkn : k+2 ≤ n) (hn : n ≤ finrank K V) :
    (exceptional (projectedRank E B) (k+1) n).card * (Fintype.card K ^ finrank K V - 1) ≤
      (level (K := K) (V := V) n).card * (Fintype.card K ^ (finrank K V - n) - 1) :=
  exceptional_probability_bound _ (projectedRank_submodular E B) hmin hb hkn hn

end Evaluation

end Puncturing23
