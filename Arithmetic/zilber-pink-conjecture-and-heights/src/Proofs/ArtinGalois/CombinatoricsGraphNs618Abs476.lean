module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BoxConvexMeasureLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt12
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart65
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart26
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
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
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

def absDef_476 {Γ : Type} (Z : towerBound → Γ) : Set h.W.M.F := {x | ConvexMeasureConeNs2 Z x ∧ ConvexMeasureConeNs14 x}

theorem core_arithmetic_mem_lem_642 {Γ : Type} (Z : towerBound → Γ) : ConvexMeasureConeNs22 (absDef_476 h Z) := by
  refine ⟨⟨Chain2.zmod_eventually_lem_12 Z, CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_170⟩, fun c x hx => ⟨ConvexMeasureNs506.convex_measure_eq_lem_7566 hx.1 c,
    h.convex_measure_prop_lem_88.2.2 c x hx.2⟩, fun x hx y hy => ⟨ConvexMeasureNs506.convex_measure_eq_lem_178 hx.1 hy.1, h.convex_measure_prop_lem_88.2.1 x y hx.2 hy.2⟩⟩

theorem sum_eq_lem_1954 {κ : Type} [Fintype κ] {Γ : κ → Type} {h_eq_hyp_9606 : ∀ k, towerBound → Γ k} (hX : CombinatoricsGraphNs454 h_eq_hyp_9606)
    {x x' : κ → h.W.M.F} (hx : ∀ k, x k ∈ absDef_476 h (h_eq_hyp_9606 k)) (hx' : ∀ k, x' k ∈ absDef_476 h (h_eq_hyp_9606 k)) :
    dist (core_arithmetic_prop_lem_1546 Finset.univ x) (core_arithmetic_prop_lem_1546 Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 ∧
      core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ x' = core_arithmetic_prop_lem_1546 Finset.univ fun k => x k ⊞₂ x' k := by
  haveI := h.artin_galois_eq_lem_1964
  obtain ⟨-, hd, -, hb⟩ := sum_eq_lem_2354 (W := h.W) (Z' := fun _ : towerBound => ()) hX
    (ConvexMeasureNs72.convex_measure_eq_lem_6748 (Loc.coreArithmeticDef_34 hX.1)) (fun k => core_arithmetic_mem_lem_642 h (h_eq_hyp_9606 k))
    (fun k y hy => ⟨hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (Chain2.zmod_eventually_lem_12 _) (Chain2.zmod_eventually_lem_12 _)
  refine ⟨?_, hb⟩
  simpa using hd

end AnalyticZeroFree.Field.Quantitative
