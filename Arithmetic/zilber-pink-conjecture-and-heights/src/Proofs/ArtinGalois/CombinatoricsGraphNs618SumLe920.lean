module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CutArtinGaloisEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumEq1818
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart9
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleFieldConvexMeasureNs1754Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

namespace ArtinGaloisNs2636
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem sum_le_lem_920 {k : ℕ} (E : h.ArtinGaloisNs1830 k) :
    h.W.ConvexMeasureNs104 (CoreArithmeticFieldNs48.lam E.z E.R) ∧ -h.sumDef_304 (CoreArithmeticFieldNs48.lam E.z E.R) ≤ ∑ v, h.height_2 (E.z v) := by
  have hw : ∀ i : CoreArithmeticFieldNs48.ConvexMeasureNs1754 E.R, h.W.ConvexMeasureNs104 ((E.z i.1).step (E.R i.1 - i.2)) :=
    fun i => (E.fin i.1).2 _
  refine ⟨ConvexMeasureNs2026.CoreArithmeticNs2876.matrix_linear_prop_lem_1896 hw, le_of_eq ?_⟩
  unfold CoreArithmeticFieldNs48.lam
  rw [h.sum_eq_lem_1308 _ hw, Fintype.sum_sigma, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [ArtinGaloisNs1896.sum_mem_lem_972 (E.fin v) (E.int v), CoreArithmeticFieldNs48.sum_mem_lem_2178 (E.R v)
    (fun a => h.sumDef_304 ((E.z v).step a)), Fin.sum_univ_eq_sum_range
    (fun j => h.sumDef_304 ((E.z v).step ((E.R v : ℝ) - (j : ℝ)))) (2 * E.R v)]

end ArtinGaloisNs2636

end AnalyticZeroFree.Field
