module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraph400
public import Proofs.MatrixLinear.CombinatoricsGraphNs618ZmodLe64
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1972Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableSuppIntegralPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCutIntegrableEq96

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026 MeasureTheory

variable {A : MatrixLinearNs110} (P : Nat.Primes)

theorem zmod_le_of_sum_lem (c : CoreArithmeticNs2430 A.M) {y : A.M.F} {R : ℕ} (hy : ConvexMeasureNs836 y R) (q : ℕ) {p : PrimeZmodPrimeStruct P × PrimeZmodPrimeStruct P}
    (hp : p ≠ 0) :
    c.matrixDef_630 (matrixDef_26 OnePoint.infty) y R - c.matrix_linear_le_lem_12 + ∑ v : ZMod P, CoreArithmeticNs28 P c v q ≤ tensorLiouvilleDef_126 (coreArithmeticDef_1612 P c p) (A.primeDef_126 P y) := by
  have hg : (matrixDef_26 (OnePoint.infty : OnePoint ℚ)).det ≠ 0 := by rw [det_ne_zero_lem_108]; exact one_ne_zero
  have hF : Integrable fun a => (c.step a).matrixDef_630 (matrixDef_26 OnePoint.infty) y R - if a < 0 then y.integrable_integral_eq_of_tendsto_lem else 0 :=
    ConvexMeasureNs168.integrable_supp_integral_eq_lem c (fun 𝔟 => 𝔟.matrixDef_630 (matrixDef_26 OnePoint.infty) y R)
      (by rw [ConvexMeasureNs168.convex_measure_eq_of_matrix_det_lem_30 hg hy, ConvexMeasureNs2080.convex_measure_eq_zero_lem_618])
      (by rw [ConvexMeasureNs168.convex_measure_eq_of_matrix_det_lem_30 hg hy, FilteredRingGrading.convex_measure_eq_lem_2104])
  have hD : Integrable fun a => (c.step a).matrix_linear_le_lem_12 := ConvexMeasureNs2050.integrable_mono_eq_lem c
  have hO : ∀ v : ZMod P, Integrable fun a => nat_deg_exists_lem P (c.step a) v q := fun v => integrable_eq_of_zmod_lem P c v q
  obtain ⟨hG, hip⟩ := ConvexMeasureNs168.integrable_integral_le_lem_6 (coreArithmeticDef_1612 P c p) (A.primeDef_126 P y)
  have hm : (A.primeDef_126 P y).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem := (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_1674 P y).1
  have matrix_linear_exists_lem_288 : ∀ a, ((c.step a).matrixDef_630 (matrixDef_26 OnePoint.infty) y R - if a < 0 then y.integrable_integral_eq_of_tendsto_lem else 0) -
      (c.step a).matrix_linear_le_lem_12 + ∑ v : ZMod P, nat_deg_exists_lem P (c.step a) v q ≤
      tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((coreArithmeticDef_1612 P c p).step a)) (A.primeDef_126 P y) - if a < 0 then (A.primeDef_126 P y).integrable_integral_eq_of_tendsto_lem else 0 := by
    intro a
    have h := zmod_le_of_sum_lem_4 P (c.deg a) hy q hp
    rw [core_arithmetic_eq_lem_6680 P c hp a, hm]
    split_ifs <;> linarith
  have hsum : ∫ a, ∑ v : ZMod P, nat_deg_exists_lem P (c.step a) v q = ∑ v : ZMod P, CoreArithmeticNs28 P c v q :=
    integral_finset_sum _ fun v _ => hO v
  calc c.matrixDef_630 (matrixDef_26 OnePoint.infty) y R - c.matrix_linear_le_lem_12 + ∑ v : ZMod P, CoreArithmeticNs28 P c v q
      = ∫ a, (((c.step a).matrixDef_630 (matrixDef_26 OnePoint.infty) y R - if a < 0 then y.integrable_integral_eq_of_tendsto_lem else 0) -
          (c.step a).matrix_linear_le_lem_12 + ∑ v : ZMod P, nat_deg_exists_lem P (c.step a) v q) := by
        have e1 := integral_add (hF.sub hD) (integrable_finset_sum Finset.univ fun v _ => hO v)
        have e2 := integral_sub hF hD
        simp only [Pi.sub_apply] at e1
        have matrix_linear_eq_lem_9940 : c.matrixDef_630 (matrixDef_26 OnePoint.infty) y R =
            ∫ a, ((c.step a).matrixDef_630 (matrixDef_26 OnePoint.infty) y R - if a < 0 then y.integrable_integral_eq_of_tendsto_lem else 0) := rfl
        have matrix_linear_eq_lem_662 : c.matrix_linear_le_lem_12 = ∫ a, (c.step a).matrix_linear_le_lem_12 := rfl
        rw [e1, e2, hsum, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662]
    _ ≤ ∫ a, (tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((coreArithmeticDef_1612 P c p).step a)) (A.primeDef_126 P y) - if a < 0 then (A.primeDef_126 P y).integrable_integral_eq_of_tendsto_lem else 0) :=
        integral_mono ((hF.sub hD).add (integrable_finset_sum _ fun v _ => hO v)) hG matrix_linear_exists_lem_288
    _ = tensorLiouvilleDef_126 (coreArithmeticDef_1612 P c p) (A.primeDef_126 P y) := hip.symm

theorem zmod_le_lem_50 (c : CoreArithmeticNs2430 A.M) (u : ℤ) {x : A.M.F} {R : ℕ} (hx : ConvexMeasureNs836 x R) {q : ℕ} (hq : 2 * R ≤ q) :
    c.matrixDef_630 (convexMeasureDef_306 u) x R ≤ tensorLiouvilleDef_126 (coreArithmeticDef_1612 P c (convexMeasureDef_372 P (u : ZMod P), 1)) (A.primeDef_126 P x) + CoreArithmeticNs28 P c (u : ZMod P) q := by
  have hg : (convexMeasureDef_306 u).det ≠ 0 := by simp [convexMeasureDef_306, Matrix.det_fin_two]
  have hp : ((convexMeasureDef_372 P (u : ZMod P), 1) : PrimeZmodPrimeStruct P × PrimeZmodPrimeStruct P) ≠ 0 := by
    intro h; exact one_ne_zero (congrArg Prod.snd h)
  have hF : Integrable fun a => (c.step a).matrixDef_630 (convexMeasureDef_306 u) x R - if a < 0 then x.integrable_integral_eq_of_tendsto_lem else 0 :=
    ConvexMeasureNs168.integrable_supp_integral_eq_lem c (fun 𝔟 => 𝔟.matrixDef_630 (convexMeasureDef_306 u) x R)
      (by rw [ConvexMeasureNs168.convex_measure_eq_of_matrix_det_lem_30 hg hx, ConvexMeasureNs2080.convex_measure_eq_zero_lem_618])
      (by rw [ConvexMeasureNs168.convex_measure_eq_of_matrix_det_lem_30 hg hx, FilteredRingGrading.convex_measure_eq_lem_2104])
  have hO : Integrable fun a => nat_deg_exists_lem P (c.step a) (u : ZMod P) q := integrable_eq_of_zmod_lem P c _ q
  obtain ⟨hG, hip⟩ := ConvexMeasureNs168.integrable_integral_le_lem_6 (coreArithmeticDef_1612 P c (convexMeasureDef_372 P (u : ZMod P), 1)) (A.primeDef_126 P x)
  have hm : (A.primeDef_126 P x).integrable_integral_eq_of_tendsto_lem = x.integrable_integral_eq_of_tendsto_lem := (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_1674 P x).1
  have matrix_linear_exists_lem_288 : ∀ a, ((c.step a).matrixDef_630 (convexMeasureDef_306 u) x R - if a < 0 then x.integrable_integral_eq_of_tendsto_lem else 0) ≤
      (tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((coreArithmeticDef_1612 P c (convexMeasureDef_372 P (u : ZMod P), 1)).step a)) (A.primeDef_126 P x) -
        if a < 0 then (A.primeDef_126 P x).integrable_integral_eq_of_tendsto_lem else 0) + nat_deg_exists_lem P (c.step a) (u : ZMod P) q := by
    intro a
    have h := zmod_le_lem_64 P (c.deg a) u hx hq
    rw [core_arithmetic_eq_lem_6680 P c hp a, hm]
    split_ifs <;> linarith
  calc c.matrixDef_630 (convexMeasureDef_306 u) x R
      = ∫ a, ((c.step a).matrixDef_630 (convexMeasureDef_306 u) x R - if a < 0 then x.integrable_integral_eq_of_tendsto_lem else 0) := rfl
    _ ≤ ∫ a, ((tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((coreArithmeticDef_1612 P c (convexMeasureDef_372 P (u : ZMod P), 1)).step a)) (A.primeDef_126 P x) -
          if a < 0 then (A.primeDef_126 P x).integrable_integral_eq_of_tendsto_lem else 0) + nat_deg_exists_lem P (c.step a) (u : ZMod P) q) :=
        integral_mono hF (hG.add hO) matrix_linear_exists_lem_288
    _ = tensorLiouvilleDef_126 (coreArithmeticDef_1612 P c (convexMeasureDef_372 P (u : ZMod P), 1)) (A.primeDef_126 P x) + CoreArithmeticNs28 P c (u : ZMod P) q := by
        rw [integral_add hG hO, ← hip]; rfl

end AnalyticZeroFree
