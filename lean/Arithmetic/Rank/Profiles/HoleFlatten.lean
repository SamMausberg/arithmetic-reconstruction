import Arithmetic.Rank.Profiles.HoleLayout

/-! Flattening the product coordinates of the pivot construction. -/
noncomputable section
namespace IndependentHoles.Layout
open Module Sum RankGap.Transfer NCPoly
variable {K R C G E I : Type} [Field K] [AddCommGroup E] [Module K E]

abbrev Source (I R C G E : Type) :=
  (I → Pivots R C G E) × (I → Columns C E)
abbrev Target (I R C G E : Type) :=
  (I → Pivots R C G E) × (R → E) × (I → PrivateRows R C E)

def columns : Source I R C G E →ₗ[K] (Cols I R C G → E) where
  toFun x j := input (x.1 j.1) (x.2 j.1) j.2
  map_add' _ _ := by
    funext j
    rcases j with ⟨_,⟨⟩ | _ | ⟨_,_⟩ | _ | _ | ⟨⟩⟩ <;> rfl
  map_smul' _ _ := by
    funext j
    rcases j with ⟨_,⟨⟩ | _ | ⟨_,_⟩ | _ | _ | ⟨⟩⟩ <;> rfl

def rows : Target I R C G E →ₗ[K] (Rows I R C G → E) where
  toFun y := Sum.elim y.2.1 (fun t => result (y.1 t.1) (y.2.2 t.1) t.2)
  map_add' _ _ := by
    funext r
    rcases r with _ | ⟨_,⟨⟩ | _ | ⟨_,_⟩ | _ | ⟨_,_⟩ | ⟨_,_⟩⟩ <;> rfl
  map_smul' _ _ := by
    funext r
    rcases r with _ | ⟨_,⟨⟩ | _ | ⟨_,_⟩ | _ | ⟨_,_⟩ | ⟨_,_⟩⟩ <;> rfl

local notation "p₀" => inl ()
local notation "p₁" => (fun i => inr (inl i))
local notation "p₂" => (fun i => inr (inr (inl i)))
local notation "p₃" => (fun i => inr (inr (inr (inl i))))
local notation "p₄" => (fun i => inr (inr (inr (inr (inl i)))))
local notation "p₅" => (fun i => inr (inr (inr (inr (inr i)))))

theorem columns_onto : Function.Surjective
    (columns : Source I R C G E →ₗ[K] (Cols I R C G → E)) := by
  intro x
  refine ⟨((fun t => (x (t,p₀),fun i => x (t,p₁ i),fun i j => x (t,p₂ (i,j)),
    fun g => x (t,p₃ g))),fun t => (fun j => x (t,p₄ j),x (t,p₅ ()))),?_⟩
  funext j
  rcases j with ⟨_,⟨⟩ | _ | ⟨_,_⟩ | _ | _ | ⟨⟩⟩ <;> rfl

theorem rows_inj : Function.Injective (rows : Target I R C G E →ₗ[K] (Rows I R C G → E)) := by
  intro x y h
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext t
    refine Prod.ext (congrFun h (inr (t,p₀))) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact funext fun i => congrFun h (inr (t,p₁ i))
    · exact funext fun i => funext fun j => congrFun h (inr (t,p₂ (i,j)))
    · exact funext fun g => congrFun h (inr (t,p₃ g))
  · exact funext fun i => congrFun h (inl i)
  · funext t
    exact Prod.ext (funext fun i => funext fun j => congrFun h (inr (t,p₄ (i,j))))
      (funext fun i => funext fun j => congrFun h (inr (t,p₅ (i,j))))

end IndependentHoles.Layout
