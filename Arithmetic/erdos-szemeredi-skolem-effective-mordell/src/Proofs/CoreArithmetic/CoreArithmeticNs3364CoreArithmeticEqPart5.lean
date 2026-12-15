import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

theorem core_arithmetic_eq_lem_4928 : IsCoreArithmeticEqPred420 := by
  intro core_arithmetic_prop_lem_3032 convex_measure_eventually_lem_14 IsMvpolyPolyCoeffEventuallyPred A d n ι _ _ K dep τ a hK _ w x b hx h_step_hyp_16176 hD
  have IsExpNormAbsExistsPred2 := convex_measure_eventually_lem_14 K hK
  have matrixMatrixDef_282 := IsMvpolyPolyCoeffEventuallyPred K hK (MatrixLinearNs1586 dep)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_34918, hComp⟩ := core_arithmetic_prop_lem_3032.MatrixLinearNs2798
  obtain ⟨h_step_hyp_41426, hL2, h_lt_hyp_998, h_step_hyp_4592⟩ := hK.core_arithmetic_le_lem_2290
  set L : ℕ := ⌈K.coreArithmeticDef_1504 4⌉₊
  have hx1 : K.ConvexMeasureNs408 1 x := hx.1
  obtain ⟨hfin, val_fld_5684, h_coeff_ne_zero_hyp_14⟩ := hx1
  obtain ⟨hrf, h_sum_eq_hyp_28, h_finrank_le_hyp_54, hrn, -, c, hc1, norm_le_lem_26, h_eq_hyp_4572⟩ :=
    core_arithmetic_prop_lem_3032.exact.matrix_linear_eq_lem_12402 A d a.q a.Λ x (1 * K.ρ) L ⌊b⌋ a.convex_measure_eq_lem_7024 hfin val_fld_5684 h_lt_hyp_998
  set r := Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have norm_le_lem_480 : K.ConvexMeasureNs408 2 r := by
    unfold CoreArithmeticNs104.ConvexMeasureNs408
    refine ⟨hrf, h_sum_eq_hyp_28.mono (by omega), ?_⟩
    have h0 := hK.core_arithmetic_le_lem_4090
    push_cast at h_coeff_ne_zero_hyp_14 ⊢
    linarith
  have h_le_hyp_4116 : 2 ≤ K.Q ^ 10 := le_trans (by norm_num) (hK.prop_fld_278.trans (Nat.le_self_pow (by norm_num) _))
  have h_step_hyp_10188 : K.CoreArithmeticNs2922 r := IsExpNormAbsExistsPred2.mid 2 r norm_le_lem_480 h_le_hyp_4116
  have h_eq_hyp_1058 := matrixMatrixDef_282.core_arithmetic_prop_lem_586 a.F w x (K.coreArithmeticDef_1504 60) 100 1 hx
  have h_eq_hyp_2670 := hComp K.S a.F x (K.coreArithmeticDef_1504 60) ((100 : ℕ) * K.π) ((1 : ℕ) * K.μ) (ConvexMeasureNs1968.IsConvexMeasureLePred110 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0))
    (ConvexMeasureNs1968.convex_measure_eq_lem_3780 _ _) (ConvexMeasureNs1968.convex_measure_eq_lem_7178 _ _) h_eq_hyp_1058
  have hπ := hK.normDef_24.1
  have hμ := hK.core_arithmetic_le_lem_5734
  have h_le_hyp_9270 := hK.convex_measure_le_lem_26 10
  have h_step_hyp_54028 : CoreArithmeticNs48.IsMvpolyPolyPropPred200 K.S a.F r (K.coreArithmeticDef_1504 60) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    h_step_hyp_34918 K.S a.F r _ _ _ _ _ _ h_eq_hyp_2670 le_rfl (by push_cast; linarith) (by push_cast; nlinarith)
  have htop := a.top r (K.coreArithmeticDef_1504 60) h_step_hyp_10188 (hK.convex_measure_lt_lem_126 60).le h_step_hyp_54028
  have matrix_eq_zero_lem_168 := hK.core_arithmetic_le_lem_4924
  have val_fld_4140 := hK.convex_measure_eventually_lem_86
  have h_le_hyp_4776 : 0 ≤ K.lam * K.J := by positivity
  have core_arithmetic_eq_lem_2660 : (K.Q : ℝ) * K.coreArithmeticDef_1504 10 = K.coreArithmeticDef_1504 9 := hK.core_arithmetic_eq_lem_21514 9
  have h_eq_hyp_8504 : (K.Q : ℝ) ^ 11 * K.coreArithmeticDef_1504 60 = K.coreArithmeticDef_1504 49 := hK.core_arithmetic_eq_lem_15244 (a := 11) (i := 49) (j := 60) rfl
  have witt_subspace_eq_lem_2668 : K.coreArithmeticDef_1504 4 * K.coreArithmeticDef_1504 4 = K.coreArithmeticDef_1504 8 * K.lam := CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_le_lem_2972 (K := K) 4 4
  have core_arithmetic_le_lem_3416 := hK.core_arithmetic_le_lem_574 (i := 9) (j := 40) (by norm_num)
  have h_eq_hyp_8040 := hK.core_arithmetic_le_lem_574 (i := 9) (j := 49) (by norm_num)
  have val_fld_3294 := hK.core_arithmetic_le_lem_574 (i := 8) (j := 9) (by norm_num)
  have matrix_linear_le_lem_512 := hK.convex_measure_lt_lem_126 4
  have h_eq_hyp_1038 := hK.convex_measure_lt_lem_126 10
  have h_eq_hyp_3816 := hK.convex_measure_lt_lem_126 40
  have t1 : K.coreArithmeticDef_1504 10 * K.J * norm_integral_eq_of_measurable_lem r.matrix_linear_eq_lem_3254 ≤ K.coreArithmeticDef_1504 9 * (K.lam * K.J) := by
    calc K.coreArithmeticDef_1504 10 * K.J * norm_integral_eq_of_measurable_lem r.matrix_linear_eq_lem_3254 ≤ K.coreArithmeticDef_1504 10 * K.J * (K.Q * K.lam) :=
          mul_le_mul_of_nonneg_left (hrn.trans h_step_hyp_16176) (by positivity)
      _ = (K.Q * K.coreArithmeticDef_1504 10) * (K.lam * K.J) := by ring
      _ = K.coreArithmeticDef_1504 9 * (K.lam * K.J) := by rw [core_arithmetic_eq_lem_2660]
  have t2 : (K.Q : ℝ) ^ 11 * K.lam * K.J * K.coreArithmeticDef_1504 60 = K.coreArithmeticDef_1504 49 * (K.lam * K.J) := by
    rw [← h_eq_hyp_8504]; ring
  have matrix_linear_le_lem_2088 : K.coreArithmeticDef_1504 40 * K.J ≤ K.coreArithmeticDef_1504 40 * (K.lam * K.J) := by
    have := mul_le_mul_of_nonneg_left val_fld_4140 (mul_nonneg h_eq_hyp_3816.le matrix_eq_zero_lem_168.le)
    nlinarith
  have matrix_linear_lt_lem_352 : K.coreArithmeticDef_1504 49 * (K.lam * K.J) + K.coreArithmeticDef_1504 40 * (K.lam * K.J) ≤ K.coreArithmeticDef_1504 9 * (K.lam * K.J) :=
    by nlinarith
  have matrix_linear_eq_lem_12402 : 4 * (K.coreArithmeticDef_1504 9 * (K.lam * K.J)) ≤ K.coreArithmeticDef_1504 8 * (K.lam * K.J) := by nlinarith
  have prop_fld_1328 : -logPrimeDef_12 d a.q a.Λ r + logPrimeDef_12 d a.q a.Λ x ≤ K.coreArithmeticDef_1504 8 * (K.lam * K.J) := by
    have hD' : logPrimeDef_12 d a.q a.Λ x ≤ 2 * (K.coreArithmeticDef_1504 9 * (K.lam * K.J)) := by linarith
    linarith
  refine ⟨c, ?_, ?_, ?_⟩
  · have h1 : (⌊b⌋ : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hc1
    linarith [Int.lt_floor_add_one b]
  · have h1 : (c : ℝ) ≤ (⌊b⌋ : ℝ) + (L : ℝ) := by exact_mod_cast norm_le_lem_26
    linarith [Int.floor_le b]
  · by_contra hlt
    push_neg at hlt
    have h_lt_hyp_890 : (0 : ℝ) < L := by exact_mod_cast h_lt_hyp_998
    have h1 : (L : ℝ) * MatrixLinearNs1182 d a.q a.Λ (x.step c) < (L : ℝ) * (-(K.coreArithmeticDef_1504 4 * K.J)) := mul_lt_mul_of_pos_left hlt h_lt_hyp_890
    have h2 : (L : ℝ) * (-(K.coreArithmeticDef_1504 4 * K.J)) ≤ K.coreArithmeticDef_1504 4 * (-(K.coreArithmeticDef_1504 4 * K.J)) :=
      mul_le_mul_of_nonpos_right h_step_hyp_41426 (by nlinarith)
    have h3 : K.coreArithmeticDef_1504 4 * (-(K.coreArithmeticDef_1504 4 * K.J)) = -(K.coreArithmeticDef_1504 8 * (K.lam * K.J)) := by
      rw [show K.coreArithmeticDef_1504 4 * (-(K.coreArithmeticDef_1504 4 * K.J)) = -((K.coreArithmeticDef_1504 4 * K.coreArithmeticDef_1504 4) * K.J) by ring, witt_subspace_eq_lem_2668]; ring
    linarith

end Arithmetic2.E.CoreArithmeticNs3364
