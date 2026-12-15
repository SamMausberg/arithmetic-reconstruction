import Arithmetic.Rank.Rational.KneserTriple
import Arithmetic.Rank.Circuits.TransferPacking

/-!
# Joining triples and common coordinates
-/
namespace RankGap.Kneser.Lift
open Module Finset Transfer Graph922
noncomputable section
open scoped Classical
variable {K W α : Type*} [Field K] [AddCommGroup W] [Module K W]
    [DecidableEq α] {d m f : ℕ} {G : SimpleGraph α}

abbrev Extra (K : Type*) (f d : ℕ) := Fin f → Fin d → K

def compatible (p : α → Block K W d) (E : Finset α) :=
  ∀ i ∈ E, ∀ j ∈ E, i ≠ j → (p i).sep (p j)

theorem compatible.insert {p : α → Block K W d} {x : α} {E : Finset α}
    (h : compatible p E) (h' : ∀ i ∈ E, (p x).sep (p i)) : compatible p (insert x E) := by
  intro i hi j hj he
  rcases mem_insert.mp hi with hix|hi'
  · subst i
    exact h' j ((mem_insert.mp hj).resolve_left (Ne.symm he))
  rcases mem_insert.mp hj with hjx|hj'
  · subst j; exact (h' i hi').symm
  exact h i hi' j hj' he

omit [DecidableEq α] in
theorem compatible.orth {p : α → Block K W d} {E : Finset α}
    (h : compatible p E) : Orth E (fun i => (p i).val) :=
  ⟨fun i _ => (p i).id,fun i hi j hj he => (h i hi j hj he).1⟩

theorem triples [FiniteDimensional K W] {v : α → Vertex K (Fin d → K) W}
    (h : Matches G v) (hw : 3*d ≤ finrank K W) (f : ℕ) :
    ∃ p : Token α f → Block K (Extra K f d × W) d,
      ∀ i j, valid G i j → compatible p (bag f i j) := by
  let P (i : α) := Block.ofVertex (v i)
  choose S hS using fun i => (P i).one_more hw
  let Q (i j : α) := if i=j then S i else P j
  have hQ (i j : α) (hij : valid G i j) : (P i).sep (Q i j) := by
    rcases hij with rfl|⟨he,hn⟩
    · simp only [Q,if_pos]; exact hS i
    rw [show Q i j = P j from if_neg he]
    exact ⟨Vertex.P_zero (h i j he hn),
      Vertex.P_zero (h j i (Ne.symm he) (fun hj => hn hj.symm))⟩
  have chooseR (i j : α) : ∃ R : Block K W d, valid G i j →
      (P i).sep R ∧ (Q i j).sep R := by
    by_cases hv : valid G i j
    · obtain ⟨R,hR⟩ := (P i).two_more _ (hQ i j hv) hw
      exact ⟨R,fun _ => hR⟩
    exact ⟨P i,fun hv' => (hv hv').elim⟩
  choose R hR using chooseR
  let X (a : Fin f) := Block.ofVertex (coordinate K (Fin d → K) a)
  let B := Extra K f d
  let p : Token α f → Block K (B × W) d := Sum.elim (fun a => (X a).left W)
    (Sum.elim (fun i => (P i).right B) (Sum.elim (fun i => (S i).right B)
      (fun z => (R z.1 z.2).right B)))
  have hg : compatible p (ground α f) := by
    intro a ha b hb he
    obtain ⟨a,_,rfl⟩ := mem_image.mp ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp hb
    apply Block.sep.left W (P:=X a) (Q:=X b)
    have ha' : a ≠ b := fun h => he (congrArg fill h)
    have off (x y : Fin f) (hxy : x ≠ y) : (X x).val * (X y).val = 0 := by
      apply Vertex.P_zero (a:=coordinate K (Fin d → K) x) (b:=coordinate K (Fin d → K) y)
      intro z
      exact Pi.single_eq_of_ne hxy _
    exact ⟨off _ _ ha',off _ _ (Ne.symm ha')⟩
  have hx (Y : Block K W d) (a : Token α f) (ha : a ∈ ground α f) :
      (Y.right B).sep (p a) := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp ha
    exact ((X a).apart Y).symm
  refine ⟨p,?_⟩
  intro i j hij
  have hp : p (core i) = (P i).right B := rfl
  have hq : p (second i j) = (Q i j).right B := by
    unfold second Q
    split <;> rfl
  have hr : p (last i j) = (R i j).right B := rfl
  obtain ⟨hi,hj⟩ := hR i j hij
  apply compatible.insert
  · apply compatible.insert
    · exact hg.insert (hx (R i j))
    intro a ha
    rw [hq]
    rcases mem_insert.mp ha with rfl|ha
    · rw [hr]; exact hj.right _
    exact hx _ _ ha
  intro a ha
  rw [hp]
  rcases mem_insert.mp ha with rfl|ha
  · rw [hq]; exact (hQ i j hij).right _
  rcases mem_insert.mp ha with rfl|ha
  · rw [hr]; exact hi.right _
  exact hx _ _ ha

theorem assemble [FiniteDimensional K W] (m : ℕ) {p : Token α f → Block K W d}
    (h : ∀ i j, valid G i j → compatible p (bag f i j)) :
    Model (graph G f m) (m*d) (fun A => ∑ a ∈ A.val,(p a).val) where
  id A := by
    obtain ⟨i,j,hv,ha⟩ := A.property
    exact ((h i j hv).orth.sum_rank ha.1).1
  rank A := by
    obtain ⟨i,j,hv,ha⟩ := A.property
    rw [(h i j hv).orth.sum_const ha.1 (fun a _ => (p a).rank),ha.2]
  zero A B he hn := by
    by_contra hz
    refine hn ⟨he,?_⟩
    rintro ⟨i,j,hv,ha,hb,hd⟩
    exact hz ((h i j hv).orth.sums_zero ha.1 hb.1 hd)

variable [Fintype α] {r : ℕ}

theorem upper (m f : ℕ) (h : r ∈ rankSet K G d) (hw : 3*d ≤ r) :
    ∃ a ∈ rankSet K (graph G f m) (m*d), a ≤ f*d + r := by
  obtain ⟨A,ha,rfl⟩ := h
  obtain ⟨p,hp⟩ := triples (factor_matches A ha) (by rwa [factor_size]) f
  have h := (assemble m hp).upper
  rw [finrank_prod,factor_size,show finrank K (Extra K f d) = f*d by
    simp [Extra,Module.finrank_pi_fintype]] at h
  exact h

end
end RankGap.Kneser.Lift
