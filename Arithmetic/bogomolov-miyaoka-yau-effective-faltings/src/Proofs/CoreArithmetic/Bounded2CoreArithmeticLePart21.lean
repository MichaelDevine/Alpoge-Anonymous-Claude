import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

section
variable {A : ConvexMeasureReductionNs} {n : ℕ} {K : CoreArithmeticNs104 A n}

private theorem core_arithmetic_le_lem_958 (h : K.CoreArithmeticNs1444) {ℓ N X₀ h_step_hyp_61914 : ℝ} (hN : 1 ≤ N) (hℓ : 0 ≤ ℓ)
    (h_le_hyp_7132 : ℓ ≤ K.L) (h_step_hyp_40824 : 0 ≤ X₀) (h_le_hyp_4282 : K.L * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2)
    (h_le_hyp_9394 : 0 ≤ h_step_hyp_61914) (h_le_hyp_12756 : h_step_hyp_61914 ≤ N * (K.Q * K.lam)) :
    ℓ * (N * K.coreArithmeticDef_1504 50 * X₀ + K.coreArithmeticDef_1504 60 * (h_step_hyp_61914 + 2 * (N * K.coreArithmeticDef_1504 50)) + 1) ≤
      N * ((K.coreArithmeticDef_1504 9 - 2 * K.coreArithmeticDef_1504 10) * K.lam * K.J) := by
  have matrix_eq_zero_lem_168 := h.core_arithmetic_le_lem_4924
  have val_fld_4140 := h.tendsto_eventually_lem_46
  have hQ := h.core_arithmetic_le_lem_6550
  have hL := h.core_arithmetic_lt_lem_774
  have val_fld_4070 : 0 ≤ N := zero_le_one.trans hN
  have hP : 0 ≤ N * (K.lam * K.J) := mul_nonneg val_fld_4070 (mul_nonneg val_fld_4140.le matrix_eq_zero_lem_168.le)
  have h_eq_hyp_4058 : (K.Q : ℝ) ^ 8 * K.coreArithmeticDef_1504 50 = K.coreArithmeticDef_1504 42 :=
    h.core_arithmetic_eq_lem_15244 (a := 8) (i := 42) (j := 50) (by norm_num)
  have h_eq_hyp_7632 : (K.Q : ℝ) ^ 31 * K.coreArithmeticDef_1504 73 = K.coreArithmeticDef_1504 42 :=
    h.core_arithmetic_eq_lem_15244 (a := 31) (i := 42) (j := 73) (by norm_num)
  have eL : K.L * K.coreArithmeticDef_1504 60 = K.coreArithmeticDef_1504 73 * K.J := CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_le_lem_6186 60
  have b₁ : ℓ * (N * K.coreArithmeticDef_1504 50 * X₀) ≤ K.coreArithmeticDef_1504 42 * (N * (K.lam * K.J)) / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 :=
      (mul_le_mul_of_nonneg_right h_le_hyp_7132 h_step_hyp_40824).trans h_le_hyp_4282
    calc ℓ * (N * K.coreArithmeticDef_1504 50 * X₀) = (N * K.coreArithmeticDef_1504 50) * (ℓ * X₀) := by ring
      _ ≤ (N * K.coreArithmeticDef_1504 50) * ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2) :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg val_fld_4070 (h.convex_measure_lt_lem_126 50).le)
      _ = K.coreArithmeticDef_1504 42 * (N * (K.lam * K.J)) / 2 := by rw [← h_eq_hyp_4058]; ring
  have b₂ : ℓ * (K.coreArithmeticDef_1504 60 * (h_step_hyp_61914 + 2 * (N * K.coreArithmeticDef_1504 50))) ≤ K.coreArithmeticDef_1504 42 * (N * (K.lam * K.J)) := by
    have h_le_hyp_7904 : K.coreArithmeticDef_1504 50 ≤ K.lam := (h.convex_measure_le_lem_3740 (Nat.zero_le 50)).trans_eq CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878
    have core_arithmetic_prop_lem_2620 : h_step_hyp_61914 + 2 * (N * K.coreArithmeticDef_1504 50) ≤ N * (K.Q * K.lam) + 2 * (N * K.lam) := by
      have := mul_le_mul_of_nonneg_left h_le_hyp_7904 val_fld_4070
      linarith
    have h_le_hyp_5894 : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have h1 := h.witt_subspace_le_of_submodule_lem_4 (i := 1) (j := 31) (by norm_num)
      rw [pow_one] at h1
      linarith [h.core_arithmetic_le_lem_3718]
    have h_le_hyp_4054 := (h.convex_measure_lt_lem_126 60).le
    have h_le_hyp_2322 := (h.convex_measure_lt_lem_126 73).le
    calc ℓ * (K.coreArithmeticDef_1504 60 * (h_step_hyp_61914 + 2 * (N * K.coreArithmeticDef_1504 50)))
        ≤ K.L * (K.coreArithmeticDef_1504 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) :=
          mul_le_mul h_le_hyp_7132 (mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 h_le_hyp_4054)
            (mul_nonneg h_le_hyp_4054 (add_nonneg h_le_hyp_9394
              (mul_nonneg zero_le_two (mul_nonneg val_fld_4070 (h.convex_measure_lt_lem_126 50).le)))) hL.le
      _ = (K.coreArithmeticDef_1504 73 * ((K.Q : ℝ) + 2)) * (N * (K.lam * K.J)) := by
          rw [show K.L * (K.coreArithmeticDef_1504 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) =
            (K.L * K.coreArithmeticDef_1504 60) * ((K.Q : ℝ) + 2) * (N * K.lam) by ring, eL]; ring
      _ ≤ (K.coreArithmeticDef_1504 73 * (K.Q : ℝ) ^ 31) * (N * (K.lam * K.J)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_le_hyp_5894 h_le_hyp_2322) hP
      _ = K.coreArithmeticDef_1504 42 * (N * (K.lam * K.J)) := by rw [← h_eq_hyp_7632]; ring
  have b₃ : ℓ ≤ K.coreArithmeticDef_1504 42 * (N * (K.lam * K.J)) := by
    have h_coeff_eq_hyp_4 : K.L ≤ K.J := div_le_self matrix_eq_zero_lem_168.le (h.convex_measure_le_lem_26 13)
    have h1 : 1 ≤ K.coreArithmeticDef_1504 42 * N * K.lam :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (h.core_arithmetic_le_lem_5704 (by norm_num)) hN) h.convex_measure_eventually_lem_86
    calc ℓ ≤ K.J := h_le_hyp_7132.trans h_coeff_eq_hyp_4
      _ ≤ (K.coreArithmeticDef_1504 42 * N * K.lam) * K.J := le_mul_of_one_le_left matrix_eq_zero_lem_168.le h1
      _ = K.coreArithmeticDef_1504 42 * (N * (K.lam * K.J)) := by ring
  have hm : 2 * K.coreArithmeticDef_1504 10 + 3 * K.coreArithmeticDef_1504 42 ≤ K.coreArithmeticDef_1504 9 := by
    have c₁ := h.core_arithmetic_le_lem_574 (i := 9) (j := 10) (by norm_num)
    have c₂ := h.core_arithmetic_le_lem_574 (i := 41) (j := 42) (by norm_num)
    have c₃ := h.convex_measure_le_lem_3740 (i := 9) (j := 41) (by norm_num)
    linarith [h.convex_measure_lt_lem_126 9, h.convex_measure_lt_lem_126 10, h.convex_measure_lt_lem_126 42]
  have h_eq_hyp_7688 := mul_le_mul_of_nonneg_right hm hP
  have h_le_hyp_5064 : 0 ≤ K.coreArithmeticDef_1504 42 * (N * (K.lam * K.J)) := mul_nonneg (h.convex_measure_lt_lem_126 42).le hP
  have hsplit : ℓ * (N * K.coreArithmeticDef_1504 50 * X₀ + K.coreArithmeticDef_1504 60 * (h_step_hyp_61914 + 2 * (N * K.coreArithmeticDef_1504 50)) + 1) =
      ℓ * (N * K.coreArithmeticDef_1504 50 * X₀) + ℓ * (K.coreArithmeticDef_1504 60 * (h_step_hyp_61914 + 2 * (N * K.coreArithmeticDef_1504 50))) + ℓ := by ring
  have hgoal : N * ((K.coreArithmeticDef_1504 9 - 2 * K.coreArithmeticDef_1504 10) * K.lam * K.J) =
      K.coreArithmeticDef_1504 9 * (N * (K.lam * K.J)) - 2 * (K.coreArithmeticDef_1504 10 * (N * (K.lam * K.J))) := by ring
  have h_step_hyp_37324 : 2 * (K.coreArithmeticDef_1504 10 * (N * (K.lam * K.J))) + 3 * (K.coreArithmeticDef_1504 42 * (N * (K.lam * K.J))) ≤
      K.coreArithmeticDef_1504 9 * (N * (K.lam * K.J)) := by
    have : (2 * K.coreArithmeticDef_1504 10 + 3 * K.coreArithmeticDef_1504 42) * (N * (K.lam * K.J)) =
        2 * (K.coreArithmeticDef_1504 10 * (N * (K.lam * K.J))) + 3 * (K.coreArithmeticDef_1504 42 * (N * (K.lam * K.J))) := by ring
    linarith
  rw [hsplit, hgoal]
  linarith
end

theorem core_arithmetic_eq_lem_24508 : IsCoreArithmeticEqPred1518 := by
  intro val_fld_5784 val_fld_3550 val_fld_2290 val_fld_5122 val_fld_4644 val_fld_2834 A n ι _ _ K dep τ h hs R q m hg N s t y
    hN hst hy
  have norm_le_lem_972 := val_fld_5784 K dep τ h hs
  have convexMeasureDef_320 := val_fld_3550 K dep τ h hs
  have hq : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg hq
  have h_step_hyp_7750 : 0 ≤ (m : ℝ) * Real.log ((q : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) diff_on_diff_exists_lem_8
  have h_le_hyp_7132 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hg.hi.trans (by linarith [h.IsSchemesCurvesNeZeroPred10.1])
  obtain ⟨a, h_step_hyp_54442, h_step_hyp_40300, h_step_hyp_3090, h_step_hyp_55284⟩ :=
    val_fld_2290 K dep τ h hs N s t ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) hst hg.lo
  have h_step_hyp_26204 : K.CoreArithmeticNs3162 R.Z (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1568 K dep)) a y (N * K.coreArithmeticDef_1504 50) 10 (K.Q ^ 10) :=
    val_fld_5122 K h (ArtinGaloisStruct12 K dep τ) R.Z a ((N : ℝ≥0) • G.wt dep s t) y _ _ _ R.val_fld_160.1 norm_le_lem_972.inj_eq_lem_582 norm_le_lem_972.kind.2
      h_step_hyp_54442 h_step_hyp_40300 hy
  have lin_indep_exists_lem : K.S.ConvexMeasureNs1988 R.Z ((10 : ℕ) * K.π) :=
    ((val_fld_4644 K h).2 R.Z (matrix_linear_le_lem_4 K dep τ) R.val_fld_160 norm_le_lem_972.card.1).1 (fun α => (norm_le_lem_972.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have h1 := h.core_arithmetic_le_lem_4868 (i := 10) (j := 59) (by norm_num)
    have h2 := h.core_arithmetic_le_lem_702 10
    omega
  have dst := (val_fld_2834 K h R.Z (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1568 K dep)) a (absDef_20 K dep τ) y R.y₀ (N * K.coreArithmeticDef_1504 50) (K.coreArithmeticDef_1504 60)
    10 100 (K.Q ^ 10) 1 lin_indep_exists_lem h_step_hyp_26204 R.val_fld_4074 le_rfl (by norm_num) hc).2.1
  have convexMeasureDef_398 := ((A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_zero_lem_526 y ((m : ℝ≥0) • R.y₀)).1
  rw [FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_lem_5064, NNReal.coe_natCast] at convexMeasureDef_398
  have hb : Real.log ((q : ℕ) : ℝ) * ((m : ℝ) * tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 R.y₀.matrix_linear_eq_lem_3254) ≤
      Real.log ((q : ℕ) : ℝ) * (A.mvpoly_poly_coeff_ne_zero_lem q).b y (R.IsConvexMeasureExistsPred2 q m) :=
    mul_le_mul_of_nonneg_left convexMeasureDef_398 diff_on_diff_exists_lem_8
  have h_step_hyp_40824 : 0 ≤ tac_step_4 K.S (absDef_20 K dep τ) 0 := by unfold tac_step_4; exact Real.sqrt_nonneg _
  have h_le_hyp_9394 : 0 ≤ tac_step_4 K.S a 0 := by unfold tac_step_4; exact Real.sqrt_nonneg _
  have hI : (m : ℝ) * Real.log ((q : ℕ) : ℝ) * (polynomialRingsDef_1168 K.S (fun x => (a x : ℝ))
      (fun x => (absDef_20 K dep τ x : ℝ)) - (N * K.coreArithmeticDef_1504 50 * tac_step_4 K.S (absDef_20 K dep τ) 0 +
        K.coreArithmeticDef_1504 60 * (tac_step_4 K.S a 0 + 2 * (N * K.coreArithmeticDef_1504 50)) + 1)) ≤
      (m : ℝ) * Real.log ((q : ℕ) : ℝ) * tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 R.y₀.matrix_linear_eq_lem_3254 :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 dst).1]) h_step_hyp_7750
  have h_sum_hyp_8 := core_arithmetic_le_lem_958 h (N := N) (Nat.one_le_cast.2 hN) h_step_hyp_7750 h_le_hyp_7132 h_step_hyp_40824 convexMeasureDef_320.all h_le_hyp_9394 h_step_hyp_3090
  linarith [h_step_hyp_55284, hI, hb, h_sum_hyp_8]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
