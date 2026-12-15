import Arithmetic.Rank.Decidability.RankSigmaFlatten

/-!
The fixed registers have a numbering independent of the input.
The delay chain occupies the next n+1 positions. The three
register-indexed variable families use three distinct residues.
-/

namespace RankUniversal.Postfix
open NCPoly Polynomial Machine Primrec
noncomputable section
variable (b : Box Unit) (n : ℕ)

abbrev Source := Slowed (Box.RegWithInput b n)
abbrev Fixed := Reg ⊕ Option b.Reg ⊕ Bool

def fixed : Fixed b → Source b n
  | .inl r => clock r
  | .inr (.inl o) => old (.inr o)
  | .inr (.inr v) => .inr (.inr v)

def dynamic (r : ℕ) : Source b n := old (.inl (index n r))

def base := Fintype.card (Fixed b)

def ordinal (r : Fixed b) : ℕ := (Fintype.equivFin (Fixed b) r).val

def label : Source b n → ℕ
  | .inl r => ordinal b (.inl r)
  | .inr (.inl (.inl i)) => base b + i.val
  | .inr (.inl (.inr o)) => ordinal b (.inr (.inl o))
  | .inr (.inr v) => ordinal b (.inr (.inr v))

theorem label_fixed (r : Fixed b) : label b n (fixed b n r) = ordinal b r := by
  rcases r with r|o|v <;> rfl

theorem label_dynamic (i : ℕ) : label b n (dynamic b n i) = base b + min i n := rfl

def sourceList :=
  (Finset.univ.toList : List (Fixed b)).map (fixed b n) ++
    (List.range (n+1)).map (dynamic b n)

theorem covers_source : Covers (sourceList b n) := by
  have hs (v : Fixed b) : fixed b n v ∈ sourceList b n :=
    List.mem_append_left _ (List.mem_map.mpr ⟨v,by simp,rfl⟩)
  rintro (r| (i|o) |v)
  · exact hs (.inl r)
  · refine List.mem_append_right _ (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,?_⟩)
    have he : index n i.val = i := Fin.ext (min_eq_left (by omega))
    rw [dynamic,he]; rfl
  · exact hs (.inr (.inl o))
  · exact hs (.inr (.inr v))

def unlabel (q : ℕ) : Source b n :=
  if h : q < base b then fixed b n ((Fintype.equivFin (Fixed b)).symm ⟨q,h⟩)
  else dynamic b n (q - base b)

theorem label_bound (x : Source b n) : label b n x ≤ base b + n := by
  have hs (v : Fixed b) : ordinal b v < base b := (Fintype.equivFin _ v).isLt
  rcases x with r| (i|o) |v
  · exact (hs (.inl r)).le.trans (Nat.le_add_right _ _)
  · exact Nat.add_le_add_left (Nat.le_of_lt_succ i.isLt) _
  · exact (hs (.inr (.inl o))).le.trans (Nat.le_add_right _ _)
  · exact (hs (.inr (.inr v))).le.trans (Nat.le_add_right _ _)

theorem unlabel_label (x : Source b n) : unlabel b n (label b n x) = x := by
  have hs (v : Fixed b) : unlabel b n (ordinal b v) = fixed b n v := by
    unfold unlabel
    rw [dif_pos (show ordinal b v < base b from (Fintype.equivFin _ v).isLt)]
    exact congrArg _ ((Fintype.equivFin (Fixed b)).symm_apply_apply v)
  rcases x with r| (i|o) |v
  · exact hs (.inl r)
  · change unlabel b n (base b + i.val) = _
    rw [unlabel,dif_neg (by omega),Nat.add_sub_cancel_left,dynamic]
    rw [show index n i.val = i from Fin.ext (min_eq_left (by omega))]
    rfl
  · exact hs (.inr (.inl o))
  · exact hs (.inr (.inr v))

def name : Letter (Source b n) → ℕ
  | .A => 0
  | .P => 1
  | .H => 2
  | .Y => 3
  | .Z => 4
  | .Z' => 5
  | .F => 6
  | .V => 7
  | .D => 8
  | .L => 9
  | .T => 10
  | .S₀ => 11
  | .S₁ => 12
  | .I₀ => 13
  | .I₁ => 14
  | .U₀ => 15
  | .U₁ => 16
  | .J₀ => 17
  | .J₁ => 18
  | .R₀₀ => 19
  | .R₀₁ => 20
  | .R₁₀ => 21
  | .R₁₁ => 22
  | .M₀₀ => 23
  | .M₀₁ => 24
  | .M₁₀ => 25
  | .M₁₁ => 26
  | .X i => (3*label b n i) + 27
  | .B i => (3*label b n i + 1) + 27
  | .C i => (3*label b n i + 2) + 27

def unname : ℕ → Letter (Source b n)
  | 0 => .A
  | 1 => .P
  | 2 => .H
  | 3 => .Y
  | 4 => .Z
  | 5 => .Z'
  | 6 => .F
  | 7 => .V
  | 8 => .D
  | 9 => .L
  | 10 => .T
  | 11 => .S₀
  | 12 => .S₁
  | 13 => .I₀
  | 14 => .I₁
  | 15 => .U₀
  | 16 => .U₁
  | 17 => .J₀
  | 18 => .J₁
  | 19 => .R₀₀
  | 20 => .R₀₁
  | 21 => .R₁₀
  | 22 => .R₁₁
  | 23 => .M₀₀
  | 24 => .M₀₁
  | 25 => .M₁₀
  | 26 => .M₁₁
  | q + 27 => if q % 3 = 0 then .X (unlabel b n (q/3))
    else if q % 3 = 1 then .B (unlabel b n (q/3))
    else .C (unlabel b n (q/3))

theorem unname_name (x : Letter (Source b n)) : unname b n (name b n x) = x := by
  have h₀ (k : ℕ) : 3*k % 3 = 0 ∧ 3*k / 3 = k := by omega
  have h₁ (k : ℕ) : (3*k+1) % 3 = 1 ∧ (3*k+1) / 3 = k := by omega
  have h₂ (k : ℕ) : (3*k+2) % 3 = 2 ∧ (3*k+2) / 3 = k := by omega
  cases x <;> first | rfl | simp [name,unname,h₀,h₁,h₂,unlabel_label]

def cap := 3*(base b + n) + 29

theorem name_bound (x : Letter (Source b n)) : name b n x ≤ cap b n := by
  have h := label_bound b n
  unfold cap
  cases x <;> simp only [name] <;> first | omega | (rename_i i; have := h i; omega)

theorem distinct : Function.Injective (fun i => index (cap b n) (name b n i)) := by
  intro x y h
  have he := congrArg Fin.val h
  simp only [index,min_eq_left (name_bound b n _)] at he
  rw [← unname_name b n x,← unname_name b n y,he]

theorem cap_prim : Primrec (cap b) :=
  nat_add.comp (nat_mul.comp (const 3) (nat_add.comp (const (base b)) Primrec.id))
    (const 29)

end
end RankUniversal.Postfix
