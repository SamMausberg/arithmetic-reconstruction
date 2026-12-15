import Arithmetic.Bases.Prefix.DeltaIndex

/-! Token counts for the final two or three columns. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {h m δ : ℕ}

lemma uniform_fibres {A B : Type*} [Finite A] [Finite B]
    (f : A → B) (t : ℕ) (h : Nat.card A = Nat.card B * t)
    (hle : ∀ b, {a | f a = b}.ncard ≤ t) : ∀ b, {a | f a = b}.ncard = t := by
  letI := Fintype.ofFinite B
  have hh : ∑ b, {a | f a = b}.ncard = ∑ _ : B, t := by
    have hs := Nat.card_congr (Equiv.sigmaFiberEquiv f)
    rw [Nat.card_sigma] at hs
    have hcard : ∀ b, Nat.card {a // f a = b} = {a | f a = b}.ncard := fun b ↦
      Nat.card_coe_set_eq {a | f a = b}
    simp_rw [hcard] at hs
    rw [hs,h]
    simp [Nat.card_eq_fintype_card]
  intro b
  exact (Finset.sum_eq_sum_iff_of_le (fun b _ ↦ hle b)).mp hh b (Finset.mem_univ _)

lemma bool_option_card : Nat.card (Option Bool) = 3 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_bool]

lemma fin_small_eq (hd : δ ≤ 1) (a b : Fin δ) : a = b := by
  apply Fin.ext
  omega

def topToken (h : ℕ) (z : ZMod m) (a : Fin δ) : Option Bool → Token h m δ
  | none => .inr (a,offset z h)
  | some b => .inl (Fin.last h,offset z (h-1),b)

namespace Schedule
variable (S : Schedule h m) {z : ZMod m}

/-- All tokens still to be placed after the two labels in each omitted
    layer have been replaced by the selected exceptional labels. -/
abbrev Remaining (δ : ℕ) :=
  (Σ p : Fin h, (S.free p) × Bool) ⊕ (Fin δ × Option Bool)

def terminal (z : ZMod m) : S.Remaining δ → Token h m δ
  | .inl ⟨p,e,b⟩ => .inl (p.castSucc,e.val,b)
  | .inr (a,b) => topToken h z a b

def block : S.Remaining δ → Option (Fin h)
  | .inl ⟨p,_⟩ => some p
  | .inr _ => none

lemma terminal_inj (hd : δ ≤ 1) (z : ZMod m) : Injective (S.terminal (δ := δ) z) := by
  rintro (⟨p,⟨e,he⟩,b⟩ | ⟨a,b⟩) (⟨q,⟨d,hd'⟩,c⟩ | ⟨u,c⟩) h
  · simp only [terminal,Sum.inl.injEq,Prod.mk.injEq] at h
    obtain ⟨hpq,rfl,rfl⟩ := h
    obtain rfl := Fin.castSucc_injective _ hpq
    rfl
  · cases c <;> simp [terminal,topToken,Fin.castSucc_ne_last] at h
  · cases b <;> simp [terminal,topToken,(Fin.castSucc_ne_last q).symm] at h
  · obtain rfl := fin_small_eq hd a u
    cases b <;> cases c <;> simp [terminal,topToken] at h ⊢
    assumption

lemma terminal_disjoint (hd : δ ≤ 1) (hz : δ = 1 → z ∉ range S.centre)
    (i : Early h) (x : Slot h δ) (y : S.Remaining δ) :
    S.early i x ≠ S.terminal z y := by
  intro he
  rcases y with ⟨p,e,b⟩ | ⟨a,b⟩
  · rcases x with ⟨s,v⟩ | d
    · simp only [early,terminal,Sum.inl.injEq,Prod.mk.injEq] at he
      exact e.property ⟨i,s,he.1,he.2.1⟩
    · contradiction
  · have hn : z ∉ range S.centre := hz (by have := a.isLt; omega)
    rcases x with ⟨s,v⟩ | d <;> cases b
    · contradiction
    · simp only [early,terminal,topToken,Sum.inl.injEq,Prod.mk.injEq] at he
      have hs : s.val = h-1 := by
        let t : Fin h := ⟨h-1,by have := i.1.isLt; omega⟩
        have he' : S.layer i t = Fin.last h := by
          rw [S.above i t (by change i.1.val ≤ h-1; omega)]
          exact Fin.ext (show h-1+1 = h by have := i.1.isLt; omega)
        exact congrArg Fin.val (S.across i (he.1.trans he'.symm))
      have he' := he.2.1
      rw [hs] at he'
      exact hn ⟨i,offset_right he'⟩
    · simp only [early,terminal,topToken,Sum.inr.injEq,Prod.mk.injEq] at he
      have hd' : d.val = 0 := by omega
      have he' := he.2
      rw [hd',Nat.cast_zero,add_zero] at he'
      exact hn ⟨i,offset_right he'⟩
    · contradiction

variable [NeZero m]

lemma terminal_count (hm : m = 2*h+δ) (hd : δ ≤ 1) :
    Nat.card (S.Remaining δ) = m * (2+δ) := by
  rw [Remaining,Nat.card_sum,Nat.card_sigma,Nat.card_prod,Nat.card_fin,bool_option_card]
  have hh : ∀ p : Fin h, Nat.card (S.free p × Bool) = (2+δ)*2 := by
    intro p
    rw [Nat.card_prod,Nat.card_coe_set_eq,S.free_count hm,nat_card_bool]
  simp_rw [hh]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> omega

def mult (δ : ℕ) : Option (Fin h) → ℕ
  | some _ => 2
  | none => δ

lemma block_count (hm : m = 2*h+δ) (hd : δ ≤ 1) (g : Option (Fin h)) :
    {x : S.Remaining δ | S.block x = g}.ncard = (2+δ) * mult δ g := by
  cases g with
  | none =>
    let f : Fin δ × Option Bool → S.Remaining δ := Sum.inr
    have he : {x : S.Remaining δ | S.block x = none} = range f := by
      ext x
      rcases x with ⟨p,e,b⟩ | ⟨a,b⟩ <;> simp [block,f]
    rw [he,ncard_range_of_injective (show Injective f from Sum.inr_injective),
      Nat.card_prod,Nat.card_fin,bool_option_card,mult]
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> omega
  | some p =>
    let f : S.free p × Bool → S.Remaining δ := fun b ↦ .inl ⟨p,b⟩
    have hi : Injective f := by
      intro a b he
      exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj he)).2
    have he : {x : S.Remaining δ | S.block x = some p} = range f := by
      ext x
      constructor
      · rcases x with ⟨q,b⟩ | b
        · intro h
          have hp : q = p := Option.some.inj h
          subst q
          exact ⟨b,rfl⟩
        · simp [block]
      · rintro ⟨b,rfl⟩
        rfl
    rw [he,ncard_range_of_injective hi,Nat.card_prod,Nat.card_coe_set_eq,
      S.free_count hm,nat_card_bool,mult]

end Schedule
end Rota.Delta
