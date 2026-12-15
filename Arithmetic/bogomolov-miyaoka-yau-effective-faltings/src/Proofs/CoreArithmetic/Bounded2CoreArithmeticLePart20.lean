import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

namespace CoreArithmeticNs3910

variable {A : ConvexMeasureReductionNs} {q : Nat.Primes}

theorem core_arithmetic_le_lem_3816 (m : ℕ) (y y' : A.M.F) :
    dist ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y)) ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_218 _ _).1.trans ?_
  rw [FilteredRingGrading.abs_eq_lem_792, FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (FilteredRingGrading.abs_le_lem_1176 (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_1214 y y') (Nat.cast_nonneg m)

theorem core_arithmetic_le_lem_4984 (g : SchemesCurvesNs400) (m : ℕ) (y : A.M.F) :
    dist (g • (A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y)) ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y)) ≤ m * dist (g • y) y := by
  have h : g • (A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y) = (A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • (g • y)) :=
    (A.convex_measure_eq_lem_3856 q g ((m : ℝ≥0) • y) y ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 y)).1.symm.trans
      (congrArg (A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 (A.toConvexMeasureNs210.convex_measure_eq_lem_4068 g (m : ℝ≥0) y))
  rw [h]
  exact core_arithmetic_le_lem_3816 m (g • y) y

end CoreArithmeticNs3910

open CoreArithmeticNs3910 in
theorem core_arithmetic_eq_lem_23494 : IsCoreArithmeticEqPred2220 := by
  intro val_fld_5784 val_fld_3550 val_fld_5506 val_fld_4644 val_fld_2834 val_fld_2424 val_fld_3934 A n ι _ _ K dep τ hK hS R q m hG
  have h_eq_hyp_7860 := val_fld_5784 K dep τ hK hS
  have h_eq_hyp_4872 := val_fld_3550 K dep τ hK hS
  have hloc : ∀ α, Loc (R.Z α) := R.val_fld_160.1
  have h_eq_hyp_6070 : ∀ α, K.val_fld_6270 ≤ matrix_linear_le_lem_4 K dep τ α := fun α => (h_eq_hyp_7860.size α).2
  have sumDef_588 : K.S.ConvexMeasureNs1988 R.Z ((10 : ℕ) * K.π) :=
    ((val_fld_4644 K hK).2 R.Z (matrix_linear_le_lem_4 K dep τ) R.val_fld_160 h_eq_hyp_7860.card.1).1 h_eq_hyp_6070 10 (by norm_num)
  have hc : (1 : ℕ) + 1 ≤ K.Q ^ 59 := by
    have h := hK.core_arithmetic_le_lem_4868 (i := 0) (j := 59) (by norm_num)
    rw [pow_zero, mul_one] at h
    linarith
  have h_le_hyp_3366 : 1 ≤ K.coreArithmeticDef_1504 60 := hK.core_arithmetic_le_lem_5704 le_rfl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨?_, ?_, ?_⟩
  ·
    have hL := val_fld_3934 K dep τ hK hS q R.Z ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • R.yp)) (((q : ℕ) : ℤ) ^ m)
      (K.π / (K.Q : ℝ) ^ 20) (m * K.coreArithmeticDef_1504 59) hloc (div_nonneg hK.normDef_24.1.le (hK.core_arithmetic_le_lem_4584 20).le)
      (mul_nonneg hm (hK.convex_measure_lt_lem_126 59).le) hG.step
    have hB := (val_fld_2424 R.Z ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • R.yp)) hloc).2.2.2 _ _ _ (R.IsConvexMeasureExistsPred2 q m) hL
    have h5 := val_fld_2834 K hK R.Z (K.polynomial_rings_eq_lem_4394 _) (absDef_20 K dep τ) (absAbsDef_14 K dep τ) R.y₀ R.yp (K.coreArithmeticDef_1504 60) (K.coreArithmeticDef_1504 60)
      100 100 1 1 sumDef_588 R.val_fld_4074 R.detDef_6.2 (by norm_num) (by norm_num) hc
    have hdist : dist R.yp R.y₀ ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.coreArithmeticDef_1504 60 + K.coreArithmeticDef_1504 60 + 1) := by
      rw [dist_comm]
      linarith [(abs_le.1 h5.1).2, h_eq_hyp_4872.coreArithmeticDef_324]
    have hd : dist ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • R.yp)) (R.IsConvexMeasureExistsPred2 q m) ≤
        m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.coreArithmeticDef_1504 60 + K.coreArithmeticDef_1504 60 + 1)) :=
      (core_arithmetic_le_lem_3816 m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left hdist hm)
    have e1 : (K.Q : ℝ) ^ 15 * (m * K.coreArithmeticDef_1504 59) = m * K.coreArithmeticDef_1504 44 := by
      rw [mul_left_comm, hK.core_arithmetic_eq_lem_15244 (a := 15) (i := 44) (j := 59) (by norm_num)]
    have h_le_hyp_5894 : 100 ≤ (K.Q : ℝ) ^ 2 := by
      have h := hK.witt_subspace_le_of_submodule_lem_4 (i := 0) (j := 2) (by norm_num)
      rwa [pow_zero, mul_one] at h
    have hunit : K.coreArithmeticDef_1504 44 + 2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.coreArithmeticDef_1504 60 + K.coreArithmeticDef_1504 60 + 1)) ≤
        2 * (K.Q : ℝ) ^ 2 * K.lam := by
      have h_le_hyp_5664 : K.coreArithmeticDef_1504 44 ≤ K.lam :=
        (hK.convex_measure_le_lem_3740 (i := 0) (j := 44) (by norm_num)).trans_eq CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878
      have h_le_hyp_4054 : K.coreArithmeticDef_1504 60 ≤ K.lam :=
        (hK.convex_measure_le_lem_3740 (i := 0) (j := 60) (by norm_num)).trans_eq CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878
      have hQl : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := mul_le_mul_of_nonneg_right h_le_hyp_5894 hK.tendsto_eventually_lem_46.le
      linarith [hK.convex_measure_eventually_lem_86]
    have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
      rw [hK.core_arithmetic_eq_lem_16542 K.π (a := 15) (i := 5) (j := 20) (by norm_num)]
      have h := hK.witt_subspace_le_of_submodule_lem_4 (i := 0) (j := 5) (by norm_num)
      rw [pow_zero, mul_one] at h
      exact div_le_div_of_nonneg_left hK.normDef_24.1.le (by norm_num) (by linarith)
    refine (val_fld_2424 R.Z (R.IsConvexMeasureExistsPred2 q m) hloc).2.1 _ _ _ _ _ hB hp ?_
    rw [e1]
    have h_eq_hyp_9392 := mul_le_mul_of_nonneg_left hunit hm
    nlinarith [hd, h_eq_hyp_9392]
  ·
    intro g hoff
    have h_step_hyp_58742 : ConvexMeasureNs2086 (R.Z ∘ Prod.map Sum.inl id) (K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep τ ∘ Sum.inl)) 0 :=
      Arithmetic2.E.core_arithmetic_eq_lem_19060.1 R.Z _ 0 R.val_fld_160
        ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
    have h_step_hyp_21830 : K.S.ConvexMeasureNs1988 (R.Z ∘ Prod.map Sum.inl id) ((10 : ℕ) * K.π) :=
      ((val_fld_4644 K hK).2 _ (matrix_linear_le_lem_4 K dep τ ∘ Sum.inl) h_step_hyp_58742 h_eq_hyp_7860.card.2.1).1 (fun α => h_eq_hyp_6070 _) 10
        (by norm_num)
    have analyticMatrixDef : IsCoreArithmeticPropPred62 id (K.polynomial_rings_eq_lem_4394 (CoreArithmeticStruct12 K dep)) (K.polynomial_rings_eq_lem_4394 (CoreArithmeticStruct12 K dep)) :=
      ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    have h_step_hyp_20590 : MatrixLinearNs2764 (convexMeasureDef_90 g (R.Z ∘ Prod.map Sum.inl id)) (matrix_linear_exists_lem_20 id (R.Z ∘ Prod.map Sum.inl id))
        ((1 : ℕ) * K.π) := by
      rw [Nat.cast_one, one_mul]
      exact hoff
    have h2 := (val_fld_5506 K hK (R.Z ∘ Prod.map Sum.inl id) (K.polynomial_rings_eq_lem_4394 (CoreArithmeticStruct12 K dep))).carry
      (R.Z ∘ Prod.map Sum.inl id) id (K.polynomial_rings_eq_lem_4394 (CoreArithmeticStruct12 K dep)) g (IsAbsLePred194 K dep τ) R.y₀ (K.coreArithmeticDef_1504 60) 99 1 1
      (fun α => hloc _) h_step_hyp_20590 analyticMatrixDef R.val_fld_2600
    have h3 := val_fld_2834 K hK (R.Z ∘ Prod.map Sum.inl id) (K.polynomial_rings_eq_lem_4394 (CoreArithmeticStruct12 K dep)) (IsAbsLePred194 K dep τ) (IsAbsLePred194 K dep τ)
      (g • R.y₀) R.y₀ (K.coreArithmeticDef_1504 60) (K.coreArithmeticDef_1504 60) 99 100 1 1 h_step_hyp_21830 h2 R.val_fld_2600 (by norm_num) (by norm_num) hc
    have hy : dist (g • R.y₀) R.y₀ ≤ 3 * K.coreArithmeticDef_1504 60 := by
      linarith [(abs_le.1 h3.1).2, h3.2.2.2.2]
    exact (core_arithmetic_le_lem_4984 g m R.y₀).trans (mul_le_mul_of_nonneg_left hy hm)
  ·
    have h4 := val_fld_2834 K hK R.Z (K.polynomial_rings_eq_lem_4394 _) (absDef_20 K dep τ) (absDef_20 K dep τ) R.y₀ R.y₀ (K.coreArithmeticDef_1504 60) (K.coreArithmeticDef_1504 60)
      100 100 1 1 sumDef_588 R.val_fld_4074 R.val_fld_4074 (by norm_num) (by norm_num) hc
    have hN : 0 ≤ norm_integral_eq_of_measurable_lem R.y₀.matrix_linear_eq_lem_3254 := by
      have h := dist_nonneg (x := (A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 R.y₀) (y := Chain2.o)
      rwa [Place.abs_eq_zero_lem_38] at h
    have hlu : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hK.IsSchemesCurvesNeZeroPred10.1]
    unfold IsLogLePred8 CoreArithmeticLawsNs.IsConvexMeasureExistsPred2
    rw [Place.abs_eq_zero_lem_38, FilteredRingGrading.abs_eq_lem_792, convex_measure_eq_lem_6884, NNReal.coe_natCast]
    calc Real.log (q : ℕ) * (m * norm_integral_eq_of_measurable_lem R.y₀.matrix_linear_eq_lem_3254) = (m * Real.log (q : ℕ)) * norm_integral_eq_of_measurable_lem R.y₀.matrix_linear_eq_lem_3254 := by ring
      _ ≤ K.L * norm_integral_eq_of_measurable_lem R.y₀.matrix_linear_eq_lem_3254 := mul_le_mul_of_nonneg_right hlu hN
      _ ≤ K.L * (tac_step_4 K.S (absDef_20 K dep τ) 0 + K.coreArithmeticDef_1504 60) :=
          mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h4.2.2.1).2]) hK.core_arithmetic_lt_lem_774.le
      _ = K.L * tac_step_4 K.S (absDef_20 K dep τ) 0 + K.coreArithmeticDef_1504 73 * K.J := by rw [mul_add, CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_le_lem_6186]
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by
          have h_le_hyp_2322 : K.coreArithmeticDef_1504 73 ≤ K.lam :=
            (hK.convex_measure_le_lem_3740 (i := 0) (j := 73) (by norm_num)).trans_eq CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878
          have h_dvd_hyp_98 := hK.witt_subspace_le_of_submodule_lem_4 (i := 0) (j := 8) (by norm_num)
          rw [pow_zero, mul_one] at h_dvd_hyp_98
          have h_le_hyp_4776 : K.coreArithmeticDef_1504 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lam / 2 * K.J :=
            mul_le_mul_of_nonneg_right (by nlinarith [hK.tendsto_eventually_lem_46]) hK.core_arithmetic_le_lem_4924.le
          linarith [h_eq_hyp_4872.all]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
