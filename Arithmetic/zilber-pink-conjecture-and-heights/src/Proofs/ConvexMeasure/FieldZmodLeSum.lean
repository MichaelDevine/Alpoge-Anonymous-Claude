module
public import Proofs.ConvexMeasure.FieldCardNe40
public import Proofs.ConvexMeasure.FieldConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2216CoreArithmeticEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1972Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableSuppIntegralPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCutIntegrableEq96

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

namespace CoreArithmeticNs2216
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}
  (Z : CoreArithmeticNs2216 B ι R)

theorem zmod_le_of_sum_lem_4 {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) {y : M.F} {n : ℕ} (hy : ConvexMeasureNs836 y n) (V : Finset (OnePoint (PrimeZmodPrimeStruct P)))
    (hV : OnePoint.infty ∉ V) (q : ℕ) {p : PrimeZmodPrimeStruct P × PrimeZmodPrimeStruct P} (hp : p ≠ 0) :
    𝔟.matrixDef_630 (matrixDef_26 OnePoint.infty) y n - 𝔟.matrix_linear_le_lem_12 + ∑ x ∈ V, Z.nat_deg_exists_lem 𝔟 x q ≤
      tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((Z.coreArithmeticDef_2102 𝔟).convex_measure_eq_lem_120 p)) (Z.primeDef_126 y) := by
  obtain ⟨hfd, -, -, -⟩ := Z.core_arithmetic_le_lem_3686 h
  set g : Matrix (Fin 2) (Fin 2) O := !![0, 1; -1, 0] with h_step_hyp_50890
  have hg : g.det = 1 := by simp [h_step_hyp_50890, Matrix.det_fin_two]
  have hgx : g.map ι = matrixDef_26 OnePoint.infty := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h_step_hyp_50890, matrixDef_26]
  have constantH : toF g = matrixDef_26 (OnePoint.infty : OnePoint 𝔽) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h_step_hyp_50890, matrixDef_26, toF]
  set q' := max q (2 * n) with hq'
  have hG := Z.convex_measure_le_of_matrix_det_lem_18 h hg hgx hy (q := q') (le_max_right _ _)
  rw [constantH] at hG
  classical
  have hB := Z.sum_le_lem_506 h (insert OnePoint.infty V) q'
  rw [Finset.sum_insert hV] at hB
  have hO : ∑ x ∈ V, Z.nat_deg_exists_lem 𝔟 x q ≤ ∑ x ∈ V, Z.nat_deg_exists_lem 𝔟 x q' :=
    Finset.sum_le_sum fun x _ => Z.det_mono_ne_zero_lem h x (le_max_left _ _)
  have h_matrix_det_ne_zero_hyp_2 : (matrixDef_26 (OnePoint.infty : OnePoint (PrimeZmodPrimeStruct P))).det ≠ 0 := by
    rw [det_ne_zero_lem_108]; exact one_ne_zero
  let D : Data2 R 1 :=
    { g := fun _ => matrixDef_26 OnePoint.infty
      det := fun _ => h_matrix_det_ne_zero_hyp_2
      IsMatrixLePred24 := fun v w hvw => absurd (Subsingleton.elim v w) hvw
      z := fun _ => Z.primeDef_126 y
      R := fun _ => n
      int := fun _ => Z.core_arithmetic_eq_lem_15428 hy }
  have hD := D.convex_measure_le_lem_2606 hfd hp
  rw [convex_measure_eq_lem_6014 D p hp] at hD
  have IsPolyCoeffNatDegLePred6 : D.IsInjSumEqPred2 (Z.coreArithmeticDef_2102 𝔟) =
      (Z.coreArithmeticDef_2102 𝔟).matrixDef_630 (matrixDef_26 OnePoint.infty) (Z.primeDef_126 y) n - (Z.coreArithmeticDef_2102 𝔟).matrix_linear_le_lem_12 := by
    simp [Data2.IsInjSumEqPred2, D]
  rw [IsPolyCoeffNatDegLePred6] at hD
  linarith

theorem sum_le_lem_780 (c : CoreArithmeticNs2430 M) {y : M.F} {n : ℕ} (hy : ConvexMeasureNs836 y n) (V : Finset (OnePoint (PrimeZmodPrimeStruct P)))
    (hV : OnePoint.infty ∉ V) (q : ℕ) {p : PrimeZmodPrimeStruct P × PrimeZmodPrimeStruct P} (hp : p ≠ 0) :
    c.matrixDef_630 (matrixDef_26 OnePoint.infty) y n - c.matrix_linear_le_lem_12 + ∑ x ∈ V, Z.CoreArithmeticNs28 c x q ≤ tensorLiouvilleDef_126 (Z.primeDef_126 y) (Z.coreArithmeticDef_1612 c p) := by
  have hg : (matrixDef_26 (OnePoint.infty : OnePoint 𝔽)).det ≠ 0 := by rw [det_ne_zero_lem_108]; exact one_ne_zero
  have hF : MeasureTheory.Integrable fun a =>
      (c.step a).matrixDef_630 (matrixDef_26 OnePoint.infty) y n - if a < 0 then y.integrable_integral_eq_of_tendsto_lem else 0 :=
    ConvexMeasureNs168.integrable_supp_integral_eq_lem c (fun 𝔟 => 𝔟.matrixDef_630 (matrixDef_26 OnePoint.infty) y n)
      (by rw [ConvexMeasureNs168.convex_measure_eq_of_matrix_det_lem_30 hg hy, ConvexMeasureNs2080.convex_measure_eq_zero_lem_618])
      (by rw [ConvexMeasureNs168.convex_measure_eq_of_matrix_det_lem_30 hg hy, FilteredRingGrading.convex_measure_eq_lem_2104])
  have hD : MeasureTheory.Integrable fun a => (c.step a).matrix_linear_le_lem_12 := ConvexMeasureNs2050.integrable_mono_eq_lem c
  have hO : ∀ x ∈ V, MeasureTheory.Integrable fun a => Z.nat_deg_exists_lem (c.step a) x q :=
    fun x _ => Z.integrable_eq_of_zmod_lem c x q
  obtain ⟨hG, hip⟩ := ConvexMeasureNs168.integrable_integral_le_lem_6 (Z.coreArithmeticDef_1612 c p) (Z.primeDef_126 y)
  have hm : (Z.primeDef_126 y).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem := (Z.convex_measure_eq_lem_1674 y).1
  have core_arithmetic_exists_lem_630 : ∀ a, (Z.coreArithmeticDef_1612 c p).step a = (Z.coreArithmeticDef_2102 (c.step a)).convex_measure_eq_lem_120 p := fun a => by
    simp only [coreArithmeticDef_1612, CoreArithmeticNs2430.convex_measure_eq_lem_120, ConvexMeasureRingNs.convex_measure_eq_lem_1106, coreArithmeticDef_1148]
  have matrix_linear_exists_lem_288 : ∀ a, ((c.step a).matrixDef_630 (matrixDef_26 OnePoint.infty) y n - if a < 0 then y.integrable_integral_eq_of_tendsto_lem else 0) -
      (c.step a).matrix_linear_le_lem_12 + ∑ x ∈ V, Z.nat_deg_exists_lem (c.step a) x q ≤
      tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((Z.coreArithmeticDef_1612 c p).step a)) (Z.primeDef_126 y) - if a < 0 then (Z.primeDef_126 y).integrable_integral_eq_of_tendsto_lem else 0 := by
    intro a
    have h := Z.zmod_le_of_sum_lem_4 (c.deg a) hy V hV q hp
    rw [core_arithmetic_exists_lem_630 a, hm]
    split_ifs <;> linarith
  have hsum : ∫ a, ∑ x ∈ V, Z.nat_deg_exists_lem (c.step a) x q = ∑ x ∈ V, Z.CoreArithmeticNs28 c x q :=
    MeasureTheory.integral_finsetSum _ hO
  rw [convex_measure_eq_lem_500]
  calc c.matrixDef_630 (matrixDef_26 OnePoint.infty) y n - c.matrix_linear_le_lem_12 + ∑ x ∈ V, Z.CoreArithmeticNs28 c x q
      = ∫ a, (((c.step a).matrixDef_630 (matrixDef_26 OnePoint.infty) y n - if a < 0 then y.integrable_integral_eq_of_tendsto_lem else 0) -
          (c.step a).matrix_linear_le_lem_12 + ∑ x ∈ V, Z.nat_deg_exists_lem (c.step a) x q) := by
        have e1 := MeasureTheory.integral_add (hF.sub hD) (MeasureTheory.integrable_finsetSum V hO)
        have e2 := MeasureTheory.integral_sub hF hD
        simp only [Pi.sub_apply] at e1
        have matrix_linear_eq_lem_9940 : c.matrixDef_630 (matrixDef_26 OnePoint.infty) y n =
            ∫ a, ((c.step a).matrixDef_630 (matrixDef_26 OnePoint.infty) y n - if a < 0 then y.integrable_integral_eq_of_tendsto_lem else 0) := rfl
        have matrix_linear_eq_lem_662 : c.matrix_linear_le_lem_12 = ∫ a, (c.step a).matrix_linear_le_lem_12 := rfl
        rw [e1, e2, hsum, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662]
    _ ≤ ∫ a, (tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((Z.coreArithmeticDef_1612 c p).step a)) (Z.primeDef_126 y) - if a < 0 then (Z.primeDef_126 y).integrable_integral_eq_of_tendsto_lem else 0) :=
        MeasureTheory.integral_mono ((hF.sub hD).add (MeasureTheory.integrable_finsetSum V hO)) hG matrix_linear_exists_lem_288
    _ = tensorLiouvilleDef_126 (Z.coreArithmeticDef_1612 c p) (Z.primeDef_126 y) := hip.symm

end CoreArithmeticNs2216

end AnalyticZeroFree.Field
