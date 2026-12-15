module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart8
import Proofs.ArtinGalois.CombinatoricsGraphNs618CutArtinGaloisEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart51
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralLeIntegrablePart4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleAbsMem34Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5
import Proofs.WittSubspace.PlacedTensorLiouvillePrimeZmodPrimePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
import Proofs.ConvexMeasure.ConvexMeasureNs186ConvexMeasureLePart3
import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNs1374
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L) (p : CoreArithmeticNs226 L) {y z : h.W.M.F}

theorem convex_measure_eq_lem_7158 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : h.W.M.F) : h.primeDef_126 p (h.W.matrix_linear_eq_lem_120 g y) = (h.A.res p.1.P).matrix_linear_eq_lem_120 g (h.primeDef_126 p y) := by
  apply FilteredRingGrading.ext; funext a
  simp only [ConvexMeasureReductionNs.primeDef_126, CoreArithmeticNs2216.primeDef_126, FilteredRingGrading.convex_measure_eq_lem_466, ConvexMeasureNs210.convex_measure_eq_lem_2926]
  rw [h.artin_galois_eq_lem_5446, h.artin_galois_eq_lem_5446]
  exact h.convex_measure_eq_zero_lem_36 p.1.P p.2 p.1.ι g _

theorem convex_measure_eq_lem_1674 (y : h.W.M.F) : (h.primeDef_126 p y).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem ∧ norm_integral_eq_of_measurable_lem (h.primeDef_126 p y) = norm_integral_eq_of_measurable_lem y := by
  exact ⟨FilteredRingGrading.convex_measure_eq_lem_2214 (h.res p).red (fun S => (h.res p).convex_measure_eq_lem_6836 S) (h.res p).witt_subspace_eq_lem_2762 y,
    (FilteredRingGrading.ConvexMeasureNs186.convex_measure_le_lem_168 (h.res p).red (fun S => (h.res p).convex_measure_eq_lem_6836 S) (h.res p).witt_subspace_eq_lem_2762 y y).2⟩

theorem convex_measure_le_lem_2554 (y z : h.W.M.F) : dist (h.primeDef_126 p y) (h.primeDef_126 p z) ≤ dist y z := by
  unfold ConvexMeasureReductionNs.primeDef_126 CoreArithmeticNs2216.primeDef_126
  simpa using (FilteredRingGrading.convex_measure_eq_lem_5148 (h.res p).red (fun S => (h.res p).convex_measure_eq_lem_6836 S) (h.res p).witt_subspace_eq_lem_2762).dist_le_mul y z

theorem convex_measure_prop_lem_1016 {δ R : ℝ} :
    (ConvexMeasureExactNs y R → ConvexMeasureExactNs (h.primeDef_126 p y) R) ∧ (IsConvexMeasureEqPred84 y δ R → IsConvexMeasureEqPred84 (h.primeDef_126 p y) δ R) := by
  exact MatrixLinearNs370.convex_measure_prop_lem_1216 (h.res p).red (fun S => (h.res p).convex_measure_eq_lem_6836 S) (h.res p).witt_subspace_eq_lem_2762

theorem witt_subspace_eq_of_prime_lem_82 (x : ConvexMeasureNs406 CombinatoricsGraphNs16) (hx : x.CombinatoricsGraphNs34) : h.primeDef_126 p (h.W.F x) = (h.A.res p.1.P).F x := by
  apply FilteredRingGrading.ext; funext a
  simp only [ConvexMeasureReductionNs.primeDef_126, CoreArithmeticNs2216.primeDef_126, FilteredRingGrading.convex_measure_eq_lem_466]
  rw [h.prop_fld_1536 x a hx, h.artin_galois_eq_lem_5446, h.prop_fld_58 p.1.P p.2 p.1.ι, ← h.A.witt_subspace_eq_of_prime_lem_82 p.1.P hx, MatrixLinearNs110.convex_measure_eq_lem_2754]

end AnalyticZeroFree.Field.ArtinGaloisNs1374
