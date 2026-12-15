import Arithmetic.Rank.Ternary.TriExecutable
import Arithmetic.Rank.Ternary.TriRawLimit

/-!
# Finite graph output with a checked adjacency function

The returned vertex indices are 0 through count−1. A graph can be
serialized as a Boolean matrix using rows. Relabelling by the certified
enumeration preserves the entire fitting-rank set at every block size.
-/

namespace RankGap.Ternary.Export

open Graph922 NCPoly

/-- A sparse graph code. Each listed ordered pair forbids both directions. -/
structure GraphCode where
  count : ℕ
  banned : List (ℕ × ℕ)
  deriving Repr

def GraphCode.edge (A : GraphCode) (i j : Fin A.count) : Bool :=
  decide (i ≠ j ∧ (i.val,j.val) ∉ A.banned ∧ (j.val,i.val) ∉ A.banned)

def GraphCode.rows (A : GraphCode) : List (List Bool) :=
  List.ofFn fun i => List.ofFn (A.edge i)

def GraphCode.graph (A : GraphCode) : SimpleGraph (Fin A.count) where
  Adj i j := A.edge i j = true
  symm := by
    intro i j h
    obtain ⟨a,b,c⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨Ne.symm a,c,b⟩
  loopless := fun _ h => (of_decide_eq_true h).1 rfl

theorem congr_subset {α β K : Type*} [Fintype α] [Fintype β] [Field K]
    {G : SimpleGraph α} {H : SimpleGraph β} (e : α ≃ β)
    (he : ∀ i j, G.Adj i j ↔ H.Adj (e i) (e j)) (N : ℕ) :
    rankSet K H N ⊆ rankSet K G N := by
  rintro _ ⟨M,fit,rfl⟩
  let u := e.symm.prodCongr (Equiv.refl (Fin N))
  refine ⟨Matrix.reindex u u M,⟨?_,?_⟩,Matrix.rank_reindex _ _ _⟩
  · intro i a b
    exact fit.1 (e i) a b
  · intro i j ne no a b
    exact fit.2 (e i) (e j) (e.injective.ne ne) (mt (he i j).mpr no) a b

theorem congr_rank {α β : Type*} [Fintype α] [Fintype β] (K : Type*) [Field K]
    {G : SimpleGraph α} {H : SimpleGraph β} (e : α ≃ β)
    (he : ∀ i j, G.Adj i j ↔ H.Adj (e i) (e j)) (N : ℕ) :
    rankSet K G N = rankSet K H N := by
  have back (i j : β) : H.Adj i j ↔ G.Adj (e.symm i) (e.symm j) := by
    rw [he,e.apply_symm_apply,e.apply_symm_apply]
  exact Set.Subset.antisymm (congr_subset e.symm back N) (congr_subset e he N)

section Render

variable {α : Type} [DecidableEq α] [Enumerated α] (B : List (α × α))

def render : GraphCode :=
  let L := (enum α).dedup
  ⟨L.length,B.map (fun p => (L.idxOf p.1,L.idxOf p.2))⟩

theorem render_mem (i j : Fin (enum α).dedup.length) :
    (i.val,j.val) ∈ (render B).banned ↔
      ((enum α).dedup.get i,(enum α).dedup.get j) ∈ B := by
  let L := (enum α).dedup
  have h : L.Nodup := List.nodup_dedup _
  have all (a : α) : a ∈ L := List.mem_dedup.mpr (in_enum a)
  change (i.val,j.val) ∈ B.map (fun p => (L.idxOf p.1,L.idxOf p.2)) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨x,y⟩,he,eq⟩
    have a : x = L.get i := (List.idxOf_inj (all x) (all _)).mp
      ((congrArg Prod.fst eq).trans (List.get_idxOf h i).symm)
    have b : y = L.get j := (List.idxOf_inj (all y) (all _)).mp
      ((congrArg Prod.snd eq).trans (List.get_idxOf h j).symm)
    rwa [a,b] at he
  · intro h'
    exact ⟨(L.get i,L.get j),h',Prod.ext (List.get_idxOf h i) (List.get_idxOf h j)⟩

theorem render_spec (G : SimpleGraph α)
    (h : ∀ x y, G.Adj x y ↔ x ≠ y ∧ (x,y) ∉ B ∧ (y,x) ∉ B) :
    ∃ e : Fin (render B).count ≃ α, ∀ i j, (render B).edge i j = true ↔ G.Adj (e i) (e j) := by
  have bij : Function.Bijective (enum α).dedup.get := by
    refine ⟨List.nodup_iff_injective_get.mp (List.nodup_dedup _),fun x => ?_⟩
    exact List.mem_iff_get.mp (List.mem_dedup.mpr (in_enum x))
  refine ⟨Equiv.ofBijective _ bij,fun i j => ?_⟩
  rw [GraphCode.edge,decide_eq_true_eq,render_mem,render_mem,h]
  exact and_congr (not_congr bij.1.eq_iff.symm) Iff.rfl

end Render

variable {Γ E : Type} [Enumerated E] [Fintype E] [DecidableEq Γ] [DecidableEq E]
    (D : Circuit Γ E)

def produce : GraphCode := render (forbidden (trim D))

theorem produce_spec :
    ∃ e : Fin (produce D).count ≃ Node (Support.Wire D) E,
      ∀ i j, (produce D).edge i j = true ↔ (Ternary.graph (Support.small D)).Adj (e i) (e j) :=
  render_spec _ _ (by intro i j; rw [←trim_eq,graph_iff])

theorem produce_rank (K : Type*) [Field K] (N : ℕ) :
    rankSet K (produce D).graph N = rankSet K (Ternary.graph (Support.small D)) N := by
  obtain ⟨e,he⟩ := produce_spec D
  exact congr_rank K e he N

theorem produce_value (K : Type*) [Field K] :
    fractionalHaemers K (produce D).graph = fractionalHaemers K (Ternary.graph (Support.small D)) := by
  simp only [fractionalHaemers,ratios,produce_rank]

variable {ι σ τ : Type} [Enumerated σ] [Enumerated τ] [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ] [DecidableEq ι] (F : Matrix σ τ (Expr ι))

/-- Compile the circuit with one simultaneous switch. -/
def switched : GraphCode := produce (Compile.circuit F)

/-- Compile the raw circuit for the normalized rank problem. -/
def raw : GraphCode := produce (Raw.circuit F)

theorem switched_rank (K : Type*) [Field K] (N : ℕ) :
    rankSet K (switched F).graph N = rankSet K (Compile.G F) N :=
  produce_rank (Compile.circuit F) _ _

theorem raw_rank (K : Type*) [Field K] (N : ℕ) :
    rankSet K (raw F).graph N = rankSet K (Raw.G F) N :=
  produce_rank (Raw.circuit F) _ _

theorem raw_value (K : Type*) [Field K] :
    fractionalHaemers K (raw F).graph = 3 ↔ Raw.Approximable F K :=
  (produce_value (Raw.circuit F) K).symm ▸ Raw.rate_three F K

open scoped Classical in
theorem switched_profile (K : Type*) [Field K] {N : ℕ} (hn : 0 < N) :
    IsLeast (rankSet K (switched F).graph N)
      (3*N + if Compile.HasSolution F K N then 0 else 1) := by
  rw [switched_rank]
  exact Compile.profile F K hn

end RankGap.Ternary.Export
