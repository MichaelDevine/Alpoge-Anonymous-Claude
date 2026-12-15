module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart41
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Smul
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogSum12

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs3154
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

theorem core_arithmetic_prop_lem_1104 {κ : Type} [Fintype κ] [DecidableEq κ] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
    {V : ∀ α, towerBound → Θ α} (hV : MatrixLinearNs1134 fun o α => V α o) (a : κ) : MatrixLinearNs1134 (V a) :=
  (convex_measure_iff_lem_316.mp hV).1 a

theorem core_arithmetic_ne_lem_106 {Γ₁ : Type} {W₁ : towerBound → Γ₁} {κ : Type} [Fintype κ] [DecidableEq κ] {Θ : κ → Type}
    [∀ α, Fintype (Θ α)] {V : ∀ α, towerBound → Θ α} (hV : MatrixLinearNs1134 fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) (a : κ) :
    Indep (V a) (mvpoly_poly_eq_lem_28 W₁ fun o (β : {β : κ // β ≠ a}) => V β.1 o) := by
  have hsplit : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (V a) fun o (β : {β : κ // β ≠ a}) => V β.1 o) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hV (Equiv.piSplitAt a Θ)
  have h' : Indep (V a) fun o (β : {β : κ // β ≠ a}) => V β.1 o := (convex_measure_iff_lem_102.mp hsplit).2.2
  have h : Indep W₁ (mvpoly_poly_eq_lem_28 (V a) fun o (β : {β : κ // β ≠ a}) => V β.1 o) :=
    (hVW.mono (fun ω ω' hω => Prod.ext (congrFun hω a) (funext fun β => congrFun hω β.1))
      (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 W₁)).symm
  exact (h.convex_measure_eq_lem_18 h').2

end AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs3154
