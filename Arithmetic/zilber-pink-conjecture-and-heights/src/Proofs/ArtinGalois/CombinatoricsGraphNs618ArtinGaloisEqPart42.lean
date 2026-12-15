module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart41
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Smul
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogSum12
import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart10
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart65
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs976
import Proofs.ArtinGalois.CombinatoricsGraphNs618HostArtinGaloisEq
import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart13
import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs3832
import Proofs.ArtinGalois.CombinatoricsGraphNs618HostArtinGaloisEqPart2
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodStruct
import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureBijPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1968
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem artin_galois_eq_lem_9054 (p : CoreArithmeticNs226 L) {Γ₁ : Type} {W₁ : towerBound → Γ₁} (hW₁ : Loc W₁) {κ : Type} [Fintype κ]
    [DecidableEq κ] {Θ : κ → Type} [∀ α, Fintype (Θ α)] {V : ∀ α, towerBound → Θ α} (hV : MatrixLinearNs1134 fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Λ : w.W.M.F} (hΛ : ConvexMeasureConeNs14 Λ) (h_step_hyp_61160 : MatrixLinearNs370.ConvexMeasureConeNs2 W₁ Λ)
    {Γ : κ → Type} {E : ∀ α, towerBound → Γ α} (hE : ∀ α, IsConvexMeasureEqPred184 (E α) W₁) (h_lt_hyp_2190 : CombinatoricsGraphNs454 E) (s : κ → ℝ≥0) :
    (w.norm_iff_lem p).b (Λ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W fun o α => V α o)
        ((w.norm_iff_lem p).nu_2 (AnalyticZeroFree.coreArithmeticDef_1216 w.W (fun α => mvpoly_poly_eq_lem_28 (E α) (V α)) s)) ≤
      (w.norm_iff_lem p).b Λ ((w.norm_iff_lem p).nu_2 (AnalyticZeroFree.coreArithmeticDef_1216 w.W (fun α => mvpoly_poly_eq_lem_28 (E α) (V α)) s)) +
        ∑ α, (s α : ℝ) * Real.log (Fintype.card (Θ α)) := by
  classical
  haveI : w.W.IsDense := Ext.artin_galois_eq_lem_1964 w.toConvexMeasureReductionNs.toExt
  set z := AnalyticZeroFree.coreArithmeticDef_1216 w.W (fun α => mvpoly_poly_eq_lem_28 (E α) (V α)) s with hz
  obtain ⟨B, h_prod_eq_hyp_14, h_mem_hyp_3366⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 hV hVW
  have htop : B.top w.W = IsMvpolyPolyIdealEqZeroPred12 w.W (fun o α => V α o) := WittSubspaceNs122.Is.top (W := w.W) h_prod_eq_hyp_14
  have h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs (B.top w.W) (B.mvpoly_poly_eq_lem_14 w.W) := PolynomialRingsNs2332.artin_galois_eq_lem_10388 w.toConvexMeasureReductionNs B
  have hsum' : B.mvpoly_poly_eq_lem_14 w.W ⊞₂ B.top w.W = 0 := by rw [convex_measure_eq_lem_5090]; exact h_eq_hyp_3362
  have h_step_hyp_9624 : CoreArithmeticNs3832 w.toConvexMeasureReductionNs (B.top w.W) := htop ▸ core_arithmetic_eq_lem_18084 h_prod_eq_hyp_14.core_arithmetic_eq_lem_236
  have h_step_hyp_5754 : CoreArithmeticNs3832 w.toConvexMeasureReductionNs (B.mvpoly_poly_eq_lem_14 w.W) := core_arithmetic_eq_lem_6630 B
  have h_step_hyp_592 : (B.top w.W).integrable_integral_eq_of_tendsto_lem = 0 := h_step_hyp_9624.convex_measure_eq_zero_lem_854
  have h_eq_zero_hyp_42 : (B.mvpoly_poly_eq_lem_14 w.W).integrable_integral_eq_of_tendsto_lem = 0 := h_step_hyp_5754.convex_measure_eq_zero_lem_854
  have h_eq_hyp_4498 := PolynomialRingsNs2332.convex_measure_eq_lem_5446 w.toConvexMeasureReductionNs B hΛ (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred (W := w.W) h_step_hyp_61160 h_mem_hyp_3366)
  have hx0 : (Λ ⊞₂ B.top w.W).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.convex_measure_eq_lem_1062, hΛ.integrable_integral_eq_of_tendsto_lem, h_step_hyp_592, add_zero]
  have hxk : FilteredRingGrading.WittSubspacePointsNs4 (B.top w.W) (B.mvpoly_poly_eq_lem_14 w.W) (Λ ⊞₂ B.top w.W) :=
    PolynomialRingsNs2332.artin_galois_prop_lem_1184 w.toConvexMeasureReductionNs B h_eq_hyp_4498.1 (FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_3640 h_eq_hyp_3362)
  have hip : tensorLiouvilleDef_126 (Λ ⊞₂ B.top w.W) (B.mvpoly_poly_eq_lem_14 w.W) + tensorLiouvilleDef_126 (Λ ⊞₂ B.top w.W) (B.top w.W) = 0 := by
    have := (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 h_eq_hyp_3362 _).1 hxk; linarith
  have abs_eq_lem_1206 := core_arithmetic_le_lem_3628 (w.norm_iff_lem p) (x := Λ ⊞₂ B.top w.W) hx0 h_eq_zero_hyp_42 h_step_hyp_592 hsum'
    (h_step_hyp_5754.core_arithmetic_eq_of_prime_lem_50 (artin_galois_eq_lem_4758 _) p h_step_hyp_9624) hip (ArtinGaloisHostNs.artin_galois_eq_zero_lem_230 (w.norm_iff_lem p) z)
  rw [FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_4070 h_eq_hyp_3362 h_eq_hyp_4498.1] at abs_eq_lem_1206
  have h_mem_hyp_1382 : ∀ α, Loc (E α) := fun α => hW₁.convex_measure_eq_lem_7476 (hE α)
  have h_eq_hyp_9734 : ∀ α, IsConvexMeasureEqPred184 (V α) (fun o α => V α o) := fun α o o' h => congrFun h α
  have h_subset_hyp_150 : ∀ α, Loc (V α) := fun α => hV.1.convex_measure_eq_lem_7476 (h_eq_hyp_9734 α)
  have h_step_hyp_21172 : z.integrable_integral_eq_of_tendsto_lem = 0 := by
    rw [hz, AnalyticZeroFree.coreArithmeticDef_1216, artin_galois_eq_zero_lem_582]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [FilteredRingGrading.integral_le_lem_12, (core_arithmetic_eq_lem_18084 (h := w.toConvexMeasureReductionNs) ((h_mem_hyp_1382 α).mvpoly_poly_eq_lem_28 (h_subset_hyp_150 α))).convex_measure_eq_zero_lem_854, mul_zero]
  have hb := ArtinGaloisNs3136.convex_measure_le_lem_492 w.toConvexMeasureReductionNs p (B.mvpoly_poly_eq_lem_14 w.W) z
  rw [core_arithmetic_eq_zero_lem_808 h_eq_zero_hyp_42, core_arithmetic_eq_zero_lem_808 h_step_hyp_21172] at hb
  have h_step_hyp_18170 : ∀ α, -Real.log (Fintype.card (Θ α)) ≤ tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 w.W) (IsMvpolyPolyIdealEqZeroPred12 w.W (mvpoly_poly_eq_lem_28 (E α) (V α))) := by
    intro α
    have hind : Indep (E α) (V α) := hVW.symm.mono (hE α) (h_eq_hyp_9734 α)
    rw [(convex_measure_eq_zero_lem_1022 (W := w.W) hind).1]
    have h1 := convex_measure_le_lem_3684 (B.mvpoly_poly_eq_lem_14 w.W) (IsMvpolyPolyIdealEqZeroPred12 w.W (E α)) (IsMvpolyPolyIdealEqZeroPred12 w.W (V α))
    have h_step_hyp_57148 : tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 w.W) (IsMvpolyPolyIdealEqZeroPred12 w.W (E α)) = 0 :=
      (PolynomialRingsNs2332.convex_measure_eq_lem_5446 w.toConvexMeasureReductionNs B (core_arithmetic_eq_lem_18084 (h_mem_hyp_1382 α)).coreArithmeticDef_824
        (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred (W := w.W) ((convex_measure_eq_lem_6708 (W := w.W) (h_mem_hyp_1382 α)).mono (hE α)) h_mem_hyp_3366)).2.2
    have h_le_hyp_12146 := PolynomialRingsNs2332.artin_galois_eq_lem_4182 w.toConvexMeasureReductionNs B (ConvexMeasureNs878.convex_measure_eq_lem_4428 (W := w.W) h_prod_eq_hyp_14 ((convex_measure_eq_lem_6708 (W := w.W) (h_subset_hyp_150 α)).mono (h_eq_hyp_9734 α)))
    have hVs := (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 h_eq_hyp_3362 _).1 h_le_hyp_12146
    have h_ne_hyp_236 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.W (V α)) (B.top w.W) = H (V α) := by
      rw [convex_measure_eq_lem_500, htop]; exact convex_measure_eq_lem_470 hV.1 (h_eq_hyp_9734 α)
    have hH := AnalyticZeroFree.log_card_sum_le_lem_20 (h_subset_hyp_150 α)
    rw [convex_measure_eq_lem_500 (B.mvpoly_poly_eq_lem_14 w.W) (IsMvpolyPolyIdealEqZeroPred12 w.W (V α))] at h1
    linarith
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : -(∑ α, (s α : ℝ) * Real.log (Fintype.card (Θ α))) ≤ tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 w.W) z := by
    refine le_trans ?_ (MatrixLinearNs370.abs_sum_le_lem_160 (B.mvpoly_poly_eq_lem_14 w.W) Finset.univ _)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [convex_measure_eq_lem_5064]
    have := mul_le_mul_of_nonneg_left (h_step_hyp_18170 α) (NNReal.coe_nonneg (s α))
    linarith
  rw [← htop]
  linarith

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1968
