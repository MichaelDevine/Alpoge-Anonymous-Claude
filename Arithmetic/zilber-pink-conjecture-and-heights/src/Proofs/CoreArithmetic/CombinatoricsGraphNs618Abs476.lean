module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BoxConvexMeasureLe
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CardLe90
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq
import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart4
import Proofs.ConvexMeasure.MatrixLinearNs370ResConvexMeasureLe
import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

variable (A : MatrixLinearNs110)

def absDef_476 {Γ : Type} (Z : towerBound → Γ) : Set A.M.F := {x | ConvexMeasureConeNs2 Z x ∧ x.integrable_integral_eq_of_tendsto_lem = 0}

theorem core_arithmetic_mem_lem_642 {Γ : Type} (Z : towerBound → Γ) : ConvexMeasureConeNs22 (absDef_476 A Z) := by
  refine ⟨⟨Chain2.zmod_eventually_lem_12 Z, FilteredRingGrading.convex_measure_eq_zero_lem_854⟩, fun c x hx => ⟨ConvexMeasureNs506.convex_measure_eq_lem_7566 hx.1 c, ?_⟩,
    fun x hx y hy => ⟨ConvexMeasureNs506.convex_measure_eq_lem_178 hx.1 hy.1, ?_⟩⟩
  · rw [FilteredRingGrading.integral_le_lem_12, hx.2, mul_zero]
  · rw [FilteredRingGrading.convex_measure_eq_lem_1062, hx.2, hy.2, add_zero]

theorem sum_eq_lem_1954 {κ : Type} [Fintype κ] {Γ : κ → Type} {h_eq_hyp_9606 : ∀ k, towerBound → Γ k} (hX : CombinatoricsGraphNs454 h_eq_hyp_9606)
    {x x' : κ → A.M.F} (hx : ∀ k, x k ∈ absDef_476 A (h_eq_hyp_9606 k)) (hx' : ∀ k, x' k ∈ absDef_476 A (h_eq_hyp_9606 k)) :
    dist (core_arithmetic_prop_lem_1546 Finset.univ x) (core_arithmetic_prop_lem_1546 Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 ∧
      core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ x' = core_arithmetic_prop_lem_1546 Finset.univ fun k => x k ⊞₂ x' k := by
  obtain ⟨-, hd, -, hb⟩ := sum_eq_lem_2354 (W := A.toConvexMeasureNs210) (Z' := fun _ : towerBound => ()) hX
    (ConvexMeasureNs72.convex_measure_eq_lem_6748 (Loc.coreArithmeticDef_34 hX.1)) (fun k => core_arithmetic_mem_lem_642 A (h_eq_hyp_9606 k))
    (fun k y hy => ⟨convex_measure_eq_lem_3976 hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (Chain2.zmod_eventually_lem_12 _) (Chain2.zmod_eventually_lem_12 _)
  refine ⟨?_, hb⟩
  simpa using hd

end AnalyticZeroFree
