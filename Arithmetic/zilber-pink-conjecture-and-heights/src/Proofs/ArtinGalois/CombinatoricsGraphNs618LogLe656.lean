module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Zmod96
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs3832
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart8
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370DefsTowerBound
public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.MatrixLinearNs1402
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem log_le_lem_656 (p : CoreArithmeticNs226 L) : 0 ≤ h.galoisLogCardDef p :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)

theorem abs_le_lem_290 (p : CoreArithmeticNs226 L) (u u' : h.W.M.F) {n : (h.norm_iff_lem p).T.toConvexMeasureNs1682.X} (hn : (h.norm_iff_lem p).convex_measure_eq_lem_7024 n = 0) :
    |(h.norm_iff_lem p).b u n - (h.norm_iff_lem p).b u' n| ≤ dist u u' * dist n Chain2.o := by
  have key := ((h.norm_iff_lem p).abs_eq_zero_lem_218 u u').2.2.2.2 n Chain2.o hn (h.norm_iff_lem p).convex_measure_eq_zero_lem_570
  simp only [(h.norm_iff_lem p).convex_measure_eq_zero_lem_268, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (FilteredRingGrading.abs_le_lem_1176 (h.norm_iff_lem p).convex_measure_eq_lem_1214 u u') dist_nonneg)

theorem abs_le_lem_2020 (ν : h.ConvexMeasureNs) (u u' : h.W.M.F) :
    |zmodDef_96 ν u - zmodDef_96 ν u'| ≤ dist u u' * h.logSumDef_12 ν := by
  unfold zmodDef_96 ConvexMeasureReductionNs.logSumDef_12
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have hw := log_le_lem_656 h p
  calc |h.galoisLogCardDef p * (h.norm_iff_lem p).b u (ν.n p) - h.galoisLogCardDef p * (h.norm_iff_lem p).b u' (ν.n p)|
      = h.galoisLogCardDef p * |(h.norm_iff_lem p).b u (ν.n p) - (h.norm_iff_lem p).b u' (ν.n p)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    _ ≤ h.galoisLogCardDef p * (dist u u' * dist (ν.n p) Chain2.o) :=
        mul_le_mul_of_nonneg_left (abs_le_lem_290 h p u u' (ν.convex_measure_eq_lem_7024 p)) hw
    _ = dist u u' * (h.galoisLogCardDef p * dist (ν.n p) Chain2.o) := by ring

theorem artin_galois_le_lem_3294 (ν : h.ConvexMeasureNs) : 0 ≤ h.logSumDef_12 ν :=
  Finset.sum_nonneg fun p _ => mul_nonneg (log_le_lem_656 h p) dist_nonneg

theorem artin_galois_le_lem_3052 {Γ Δ : Type} {W₀ : towerBound → Γ} {Z : towerBound → Δ} (hW : Loc W₀) (IsConvexMeasureExistsPred82 : Loc Z)
    (val_fld_454 : Indep W₀ Z) {S t : h.W.M.F} (hS : ConvexMeasureConeNs14 S) (h_le_hyp_5150 : ConvexMeasureConeNs2 Z S) (ht : ConvexMeasureConeNs14 t) (h_step_hyp_30354 : ConvexMeasureConeNs2 W₀ t)
    (htP : CoreArithmeticNs3832 h t) (p : CoreArithmeticNs226 L) : 0 ≤ (h.norm_iff_lem p).b S ((h.norm_iff_lem p).nu_2 t) := by
  haveI := h.artin_galois_eq_lem_1964
  have h0 : tensorLiouvilleDef_126 t S = 0 := MatrixLinearNs370.convex_measure_eq_zero_lem_192 val_fld_454 ht h_step_hyp_30354 h_le_hyp_5150
  have hc : tensorLiouvilleDef_126 S.matrix_linear_eq_lem_3254 t.matrix_linear_eq_lem_3254 = 0 := by
    rw [FilteredRingGrading.convex_measure_eq_lem_3122 (h.norm_iff_lem p).convex_measure_eq_lem_1214, MatrixLinearNs370.ConvexMeasureConeNs14.integrable_integral_eq_of_tendsto_lem hS, convex_measure_eq_lem_500, h0]; ring
  exact hc ▸ ((h.norm_iff_lem p).convex_measure_eq_zero_lem_526 S t).1

end AnalyticZeroFree.Field.Quantitative.MatrixLinearNs1402
