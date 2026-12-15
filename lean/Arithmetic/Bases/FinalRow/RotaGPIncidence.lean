import Arithmetic.Bases.FinalRow.RotaGPRank

open Matrix Module Submodule Set
open scoped Classical

noncomputable section
namespace Rota.Field5.GP

variable {K : Type*} [Field K]

/-! Incidence of pair spans with a common transversal line. -/

abbrev Flat (K : Type*) [Field K] := Submodule K (Vec K)

lemma positive_inf {A B : Flat K} (h : ¬ Disjoint A B) :
    1 ≤ finrank K (A ⊓ B : Flat K) :=
  Submodule.one_le_finrank_iff.2 (by rwa [disjoint_iff] at h)

lemma lift_disjoint {P A B : Flat K} (h : Disjoint P (A ⊓ B)) :
    Disjoint (P ⊓ A) (P ⊓ B) :=
  Submodule.disjoint_def.2 (fun x a b ↦ Submodule.disjoint_def.1 h x a.1 ⟨a.2,b.2⟩)

lemma plane_le {P A B : Flat K} (hr : finrank K P ≤ 2)
    (ha : ¬ Disjoint P A) (hb : ¬ Disjoint P B)
    (hd : Disjoint (P ⊓ A) (P ⊓ B)) : P ≤ A ⊔ B := by
  have h1 := positive_inf ha
  have h2 := positive_inf hb
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (P ⊓ A) (P ⊓ B)
  rw [Submodule.finrank_eq_zero.2 (disjoint_iff.1 hd)] at h3
  have he : P ⊓ A ⊔ P ⊓ B = P := Submodule.eq_of_le_of_finrank_le
    (sup_le inf_le_left inf_le_left) (by omega)
  exact he ▸ (sup_le_sup (inf_le_right (a:=P) (b:=A)) (inf_le_right (a:=P) (b:=B)))

lemma plane_le_disjoint {P A B : Flat K} (hr : finrank K P ≤ 2)
    (ha : ¬ Disjoint P A) (hb : ¬ Disjoint P B) (hd : Disjoint A B) :
    P ≤ A ⊔ B :=
  plane_le hr ha hb (hd.mono inf_le_right inf_le_right)

lemma unique_line {P Q A B C : Flat K}
    (hP : finrank K P = 2) (hQ : finrank K Q = 2)
    (hA : finrank K A ≤ 2) (hB : finrank K B ≤ 2) (hC : finrank K C ≤ 2)
    (h4 : finrank K (A ⊔ B : Flat K) = 4) (ht : A ⊔ B ⊔ C = ⊤)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hpa : ¬ Disjoint P A) (hpb : ¬ Disjoint P B) (hpc : ¬ Disjoint P C)
    (hqa : ¬ Disjoint Q A) (hqb : ¬ Disjoint Q B) (hqc : ¬ Disjoint Q C) :
    P = Q := by
  let R := (A ⊔ B) ⊓ C
  have hpab := plane_le_disjoint hP.le hpa hpb hab
  have hqab := plane_le_disjoint hQ.le hqa hqb hab
  have hr : finrank K R ≤ 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (A ⊔ B) C
    rw [ht,finrank_top,h4] at h
    have hk : finrank K (Vec K) = 5 := by simp [Vec,Idx]
    unfold R
    omega
  have heP : P ⊓ C = R := Submodule.eq_of_le_of_finrank_le
    (inf_le_inf_right _ hpab) (hr.trans (positive_inf hpc))
  have heQ : Q ⊓ C = R := Submodule.eq_of_le_of_finrank_le
    (inf_le_inf_right _ hqab) (hr.trans (positive_inf hqc))
  have hR : R ≤ P ⊓ Q := le_inf (heP ▸ inf_le_left) (heQ ▸ inf_le_left)
  have hp := positive_inf hpc
  rw [heP] at hp
  by_cases h : 2 ≤ finrank K (P ⊓ Q : Flat K)
  · exact (Submodule.eq_of_le_of_finrank_le (inf_le_left (a:=P) (b:=Q)) (hP.le.trans h)).symm.trans
      (Submodule.eq_of_le_of_finrank_le inf_le_right (hQ.le.trans h))
  have he : R = P ⊓ Q := Submodule.eq_of_le_of_finrank_le hR (by omega)
  have hle : P ⊓ Q ≤ C := he ▸ (show R ≤ C from inf_le_right)
  have ha : A ≤ P ⊔ Q := plane_le hA (mt (fun h ↦ h.symm) hpa) (mt (fun h ↦ h.symm) hqa)
    (lift_disjoint (hac.mono le_rfl hle))
  have hb : B ≤ P ⊔ Q := plane_le hB (mt (fun h ↦ h.symm) hpb) (mt (fun h ↦ h.symm) hqb)
    (lift_disjoint (hbc.mono le_rfl hle))
  have hl := Submodule.finrank_mono (sup_le ha hb)
  have hd := Submodule.finrank_sup_add_finrank_inf_eq P Q
  rw [he] at hp
  omega

lemma five_span {a b c d e : Vec K} (h : LinearIndependent K ![a,b,c,d,e]) :
    span K {a,b} ⊔ span K {c,d} ⊔ span K {e} = ⊤ := by
  have ht := h.span_eq_top_of_card_eq_finrank (by simp [Vec,Idx])
  rw [← top_le_iff,← ht]
  apply span_le.2
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact (le_sup_left.trans le_sup_left : span K {a,b} ≤ _) left_span
  · exact (le_sup_left.trans le_sup_left : span K {a,b} ≤ _) right_span
  · exact (le_sup_right.trans le_sup_left : span K {c,d} ≤ _) left_span
  · exact (le_sup_right.trans le_sup_left : span K {c,d} ≤ _) right_span
  · exact (le_sup_right : span K {e} ≤ _) (subset_span rfl)

lemma span_single_bound (e : Vec K) : finrank K (span K {e}) ≤ 1 := by
  refine (finrank_span_le_card ({e} : Set (Vec K))).trans ?_
  simp

lemma split_ranks {A B C : Flat K} (ha : finrank K A ≤ 2) (hb : finrank K B ≤ 2)
    (hc : finrank K C ≤ 1) (ht : A ⊔ B ⊔ C = ⊤) :
    finrank K (A ⊔ B : Flat K) = 4 ∧ Disjoint A B ∧ Disjoint (A ⊔ B) C ∧
      Disjoint A (B ⊔ C) ∧ finrank K (B ⊔ C : Flat K) = 3 ∧ finrank K C = 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq A B
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (A ⊔ B) C
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq B C
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq A (B ⊔ C)
  rw [ht,finrank_top] at h2
  rw [← sup_assoc,ht,finrank_top] at h4
  have hk : finrank K (Vec K) = 5 := by simp [Vec,Idx]
  simp only [disjoint_iff,← Submodule.finrank_eq_zero]
  omega

end Rota.Field5.GP
