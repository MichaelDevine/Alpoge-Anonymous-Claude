module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618PolynomialRingsMvpoly
import Proofs.CoreArithmetic.FieldToF
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart61
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure562Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart78
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmetic2Part4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart49

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNs2682
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem sum_integral_mem_lem_6 (ν : h.ConvexMeasureNs) (s : Finset (CoreArithmeticNs226 L)) (u : ∀ p : CoreArithmeticNs226 L, (h.A.res p.1.P).M.F)
    (h_eq_hyp_8354 : ∀ p, (u p).integrable_integral_eq_of_tendsto_lem = 0) {y : h.W.M.F} (hy : h.ConvexMeasureReductionNs2 y) :
    ∫ a, polynomial_rings_prop_of_mvpoly_poly_lem_412 h ν s u (y.step a) = -h.logSumDef_14 ν y + ∑ p ∈ s, h.galoisLogCardDef p * tensorLiouvilleDef_126 (h.primeDef_126 p y) (u p) := by
  classical
  have hfin := hy.1
  have hb : ∀ p, Integrable fun a =>
      (h.norm_iff_lem p).T.convexMeasureDef_562 ((h.norm_iff_lem p).IsPolynomialRingsExistsPred102 (y.step a)) (ν.n p).pt.1 := fun p =>
    FilteredRingGrading.integrable_eq_lem_136 hfin (fun S => (h.norm_iff_lem p).T.convexMeasureDef_562 ((h.norm_iff_lem p).IsPolynomialRingsExistsPred102 S) (ν.n p).pt.1)
      (by rw [Place.matrix_eq_lem_1346]; exact Closed2.card_abs_eq_zero_lem_12 (ν.n p).pt.2)
      (by rw [Place.core_arithmetic_eq_lem_14748, Closed2.ConvexMeasureNs744.convex_measure_eq_lem_3062 (ν.n p).pt.2]; exact ν.convex_measure_eq_lem_7024 p)
  have core_arithmetic_exists_lem_630 : ∀ p a, (h.primeDef_126 p y).step a = (h.res p).red (y.step a) := fun p a => by
    simp [ConvexMeasureReductionNs.primeDef_126, CoreArithmeticNs2216.primeDef_126, FilteredRingGrading.convex_measure_eq_lem_466]
  have hip : ∀ p, Integrable fun a => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((h.res p).red (y.step a))) (u p) := fun p => by
    simpa [core_arithmetic_exists_lem_630, h_eq_hyp_8354] using FilteredRingGrading.integrable_le_lem_10 (h.primeDef_126 p y) (u p)
  have h_step_hyp_6962 : ∀ p, tensorLiouvilleDef_126 (h.primeDef_126 p y) (u p) = ∫ a, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((h.res p).red (y.step a))) (u p) :=
    fun p => by rw [FilteredRingGrading.integrable_integral_le_lem_6]; simp [core_arithmetic_exists_lem_630, h_eq_hyp_8354]
  have h_step_hyp_9888 : ∀ p, (h.norm_iff_lem p).b y (ν.n p) =
      ∫ a, (h.norm_iff_lem p).T.convexMeasureDef_562 ((h.norm_iff_lem p).IsPolynomialRingsExistsPred102 (y.step a)) (ν.n p).pt.1 :=
    fun p => (h.norm_iff_lem p).integral_eq_lem_404 y hfin _ (ν.convex_measure_eq_lem_7024 p)
  have hd := Ext.integrable_le_lem_2 h.toExt hy
  have hB := integrable_finset_sum ν.supp fun p _ => (hb p).const_mul (h.galoisLogCardDef p)
  have hI := integrable_finset_sum s fun p _ => (hip p).const_mul (h.galoisLogCardDef p)
  have h_step_hyp_38314 : Integrable fun a => h.sumDef_304 (y.step a) +
      ∑ p ∈ ν.supp, h.galoisLogCardDef p * (h.norm_iff_lem p).T.convexMeasureDef_562 ((h.norm_iff_lem p).IsPolynomialRingsExistsPred102 (y.step a)) (ν.n p).pt.1 :=
    hd.add hB
  simp only [polynomial_rings_prop_of_mvpoly_poly_lem_412]
  rw [integral_add h_step_hyp_38314 hI, integral_add hd hB,
    integral_finset_sum _ fun p _ => (hb p).const_mul (h.galoisLogCardDef p),
    integral_finset_sum _ fun p _ => (hip p).const_mul (h.galoisLogCardDef p)]
  simp only [integral_const_mul, ← h_step_hyp_9888, ← h_step_hyp_6962, ConvexMeasureReductionNs.logSumDef_14, Ext.height_2]
  ring

end AnalyticZeroFree.Field.ArtinGaloisNs2682
