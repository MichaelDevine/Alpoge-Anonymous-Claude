module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Zmod96
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs3832
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart8
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370DefsTowerBound
public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.MatrixLinearNs1402
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

def artinGaloisDef_1458 (ν : h.ConvexMeasureNs) (t : CoreArithmeticNs226 L → h.W.M.F) (γ : convexMeasureDef_312) : h.ConvexMeasureNs where
  supp := ν.supp
  n p := (h.norm_iff_lem p).nu_2 (γ • t p)
  convex_measure_eq_lem_7024 p := ((h.norm_iff_lem p).abs_eq_zero_lem_218 (γ • t p) (γ • t p)).2.1

theorem matrix_linear_eq_of_submodule_zmod_lem_10 (p : CoreArithmeticNs226 L) (γ : convexMeasureDef_312) (u t : h.W.M.F) :
    (h.norm_iff_lem p).b (γ • u) ((h.norm_iff_lem p).nu_2 (γ • t)) = (h.norm_iff_lem p).b u ((h.norm_iff_lem p).nu_2 t) := by
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_14, h.artin_galois_eq_lem_2948 p γ t, h.core_arithmetic_eq_lem_3396 p γ u]

theorem artin_galois_eq_lem_3546 (ν : h.ConvexMeasureNs) (t : CoreArithmeticNs226 L → h.W.M.F) (ht : ∀ p ∈ ν.supp, ν.n p = (h.norm_iff_lem p).nu_2 (t p))
    (γ : convexMeasureDef_312) {y : h.W.M.F} (hy : h.ConvexMeasureReductionNs2 y) : h.logSumDef_14 (artinGaloisDef_1458 h ν t γ) (γ • y) = h.logSumDef_14 ν y := by
  have hH : h.height_2 (γ • y) = h.height_2 y := by
    rw [ConvexMeasureNs210.convex_measure_eq_lem_14]
    exact h.convex_measure_eq_lem_6412 γ hy
  have hs : ∑ p ∈ (artinGaloisDef_1458 h ν t γ).supp, h.galoisLogCardDef p * (h.norm_iff_lem p).b (γ • y) ((artinGaloisDef_1458 h ν t γ).n p) =
      ∑ p ∈ ν.supp, h.galoisLogCardDef p * (h.norm_iff_lem p).b y (ν.n p) :=
    Finset.sum_congr rfl fun p hp => by
      rw [show (artinGaloisDef_1458 h ν t γ).n p = (h.norm_iff_lem p).nu_2 (γ • t p) from rfl, ht p hp, matrix_linear_eq_of_submodule_zmod_lem_10 h p γ y (t p)]
  rw [ConvexMeasureReductionNs.logSumDef_14, ConvexMeasureReductionNs.logSumDef_14, hH, hs]

theorem artin_galois_eq_lem_2014 (ν : h.ConvexMeasureNs) (t : CoreArithmeticNs226 L → h.W.M.F) (ht : ∀ p ∈ ν.supp, ν.n p = (h.norm_iff_lem p).nu_2 (t p))
    (γ : convexMeasureDef_312) : h.logSumDef_12 (artinGaloisDef_1458 h ν t γ) = h.logSumDef_12 ν := by
  rw [ConvexMeasureReductionNs.logSumDef_12, ConvexMeasureReductionNs.logSumDef_12]
  refine Finset.sum_congr rfl fun p hp => ?_
  have e : dist ((h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 γ ((h.norm_iff_lem p).nu_2 (t p))) Chain2.o = dist ((h.norm_iff_lem p).nu_2 (t p)) Chain2.o := by
    conv_lhs => rw [← (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convex_measure_eq_lem_6376 γ]
    exact ((h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convex_measure_eq_lem_5640 γ).dist_eq _ _
  rw [show (artinGaloisDef_1458 h ν t γ).n p = (h.norm_iff_lem p).nu_2 (γ • t p) from rfl, ht p hp, ConvexMeasureNs210.convex_measure_eq_lem_14,
    h.artin_galois_eq_lem_2948 p γ (t p)]
  exact congrArg (fun r => h.galoisLogCardDef p * r) e

end AnalyticZeroFree.Field.Quantitative.MatrixLinearNs1402
