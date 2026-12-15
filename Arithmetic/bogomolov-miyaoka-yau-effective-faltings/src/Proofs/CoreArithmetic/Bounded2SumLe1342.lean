import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe
import Proofs.CoreArithmetic.CoreArithmeticNs908CoreArithmeticEq
import Proofs.CoreArithmetic.GFramesAbsLt332

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20 sumDef_428 CoreArithmeticNs82 IsWittSubspaceLePred124 IsCoreArithmeticExistsPred358)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

variable {ι : Type} [Finite ι] [DecidableEq ι]

private theorem sum_le_lem_1342 {n : ℕ} {dep : ι → ℕ} (h_lin_indep_not_hyp : ∀ l, dep l ≤ n) (κ : ℝ)
    (hκ : 0 ≤ κ) (s t : WittSubspaceNs122 dep → ℝ≥0) (β : WittSubspaceNs122 dep) (hβ : 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β) :
    κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * matrixMatrixDef_4 (MatrixLinearNs1586 dep) n κ x y * G.wt dep s t y := by
  have hnn : ∀ x y, 0 ≤ (G.wt (n := n) dep s t x : ℝ) * matrixMatrixDef_4 (MatrixLinearNs1586 dep) n κ x y * G.wt dep s t y := by
    intro x y
    have : 0 ≤ matrixMatrixDef_4 (MatrixLinearNs1586 dep) n κ x y := by
      unfold matrixMatrixDef_4
      split_ifs <;> positivity
    positivity
  have hj : G.WittSubspaceNs122.coreArithmeticDef_96 β < n := G.abs_lt_lem_466 h_lin_indep_not_hyp β
  have key : ∀ (b : Bool) (u : ℝ≥0), 1 / 2 ≤ u → (u = if b then t β else s β) →
      κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * matrixMatrixDef_4 (MatrixLinearNs1586 dep) n κ x y * G.wt dep s t y := by
    intro b u hu combinatoricsGraphDef_132
    set x₀ : MatrixLinearNs1586 dep × Fin n := ((β, b), ⟨G.WittSubspaceNs122.coreArithmeticDef_96 β, hj⟩)
    have hw : (G.wt (n := n) dep s t x₀ : ℝ) = u := by
      cases b <;> simp [x₀, G.wt, combinatoricsGraphDef_132]
    have hg : matrixMatrixDef_4 (MatrixLinearNs1586 dep) n κ x₀ x₀ = ((G.WittSubspaceNs122.coreArithmeticDef_96 β : ℕ) + 1) * κ := by
      simp [matrixMatrixDef_4, x₀]
    have hu' : (1 / 2 : ℝ) ≤ u := by exact_mod_cast hu
    have hj1 : (1 : ℝ) ≤ (G.WittSubspaceNs122.coreArithmeticDef_96 β : ℕ) + 1 := by
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (G.WittSubspaceNs122.coreArithmeticDef_96 β : ℕ))]
    calc κ / 4 ≤ (u : ℝ) * (((G.WittSubspaceNs122.coreArithmeticDef_96 β : ℕ) + 1) * κ) * u := by
          have h1 : κ ≤ ((G.WittSubspaceNs122.coreArithmeticDef_96 β : ℕ) + 1) * κ := le_mul_of_one_le_left hκ hj1
          nlinarith [mul_le_mul hu' hu' (by norm_num) (by linarith)]
      _ = (G.wt (n := n) dep s t x₀ : ℝ) * matrixMatrixDef_4 (MatrixLinearNs1586 dep) n κ x₀ x₀ * G.wt dep s t x₀ := by
          rw [hw, hg]
      _ ≤ ∑ y, (G.wt (n := n) dep s t x₀ : ℝ) * matrixMatrixDef_4 (MatrixLinearNs1586 dep) n κ x₀ y * G.wt dep s t y :=
          Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ _)
      _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y, (G.wt (n := n) dep s t x : ℝ) *
            matrixMatrixDef_4 (MatrixLinearNs1586 dep) n κ x y * G.wt dep s t y)
            (fun x _ => Finset.sum_nonneg fun y _ => hnn x y)
            (Finset.mem_univ _)
  rcases hβ with h | h
  · exact key false (s β) h rfl
  · exact key true (t β) h rfl

private theorem abs_le_lem_332 {L : Type*} [CoreArithmeticExtendNs4 L] (w : FilteredRingGrading L) (x x' : ℝ) :
    ConvexMeasureNs2062.convexMeasureDef_34 (w.step x) (w.step x') ≤ |ConvexMeasureNs2062.val (w.step x) - ConvexMeasureNs2062.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [ConvexMeasureNs2062.convex_measure_le_lem_2826, ConvexMeasureNs2062.convex_measure_eq_lem_1834 (w.anti h)]
    exact le_abs_self _
  · rw [ConvexMeasureNs2062.convex_measure_eq_lem_1834 (w.anti h), abs_sub_comm]
    exact le_abs_self _

theorem combinatorics_graph_eq_lem_3978 : IsCoreArithmeticEqPred1146 := by
  intro h_step_hyp_33324 _ _ h_step_hyp_52946 A n ι _ _ K dep τ a hK hS N c z s t y l b h hN hw hy hl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_step_hyp_44056, h_step_hyp_50254, h_le_hyp_12420, -⟩ := Arithmetic2.E.CoreArithmeticNs908.core_arithmetic_eq_lem_25350
  obtain ⟨h_step_hyp_32352, h_step_hyp_11990⟩ := hy
  obtain ⟨h_nat_deg_eq_hyp, IsPolyCoeffNatDegLePred6⟩ := (h_step_hyp_52946 K hK).step c y l h_step_hyp_32352
  have val_fld_4140 := hK.tendsto_eventually_lem_46
  refine ⟨h_nat_deg_eq_hyp, ?_, ?_⟩
  · have h_le_hyp_11280 : (100 : ℝ) ≤ K.D₀ := by
      have := hK.witt_subspace_le_of_submodule_lem_4 (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (hK.combinatorics_graph_le_lem_480.trans hK.low.2.2.1)
    push_cast
    linarith
  refine (h_step_hyp_33324 K.S).mono h_step_hyp_11990 (by push_cast; nlinarith [hK.core_arithmetic_le_lem_5734]) fun P hP hPR E hE => ?_
  obtain ⟨hF, hT⟩ := hPR
  have h_exp_le_hyp_114 : IsZmodZmodExistsPred4 ((P.1 : ℕ) ^ n) a.F E ((90 : ℕ) * K.π) := by exact_mod_cast hE
  have hdy := hT E h_exp_le_hyp_114
  have hU : MatrixLinearNs1134 (fun ω α => E α ω) := hE.1
  have matrix_eq_zero_lem_168 := (K.S.cont P hP).IsAbsExistsPred204
  set w := K.S.IsConvexMeasureExistsPred2 (coreArithmeticDef_1100 K dep z) (G.wt dep s t) P E with h_step_hyp_24272
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : K.S.IsConvexMeasureExistsPred2 (coreArithmeticDef_1100 K dep z) ((N : ℝ≥0) • G.wt dep s t) P E = (N : ℝ≥0) • w :=
    matrix_eq_zero_lem_168.smul E _ _ _ hU hF
  have h_le_hyp_1950 : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with h_step_hyp_8376
  have hd : dist (A.primeDef_126 P y') w ≤ K.coreArithmeticDef_1504 52 := by
    have hw' : w = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • w) := (inv_smul_smul₀ h_le_hyp_1950.ne' w).symm
    rw [h_step_hyp_8376, ConvexMeasureReductionNs.convex_measure_eq_lem_6320, hw', ← polynomial_rings_eq_of_mvpoly_poly_lem_560, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) *
          dist (A.primeDef_126 P y) (K.S.IsConvexMeasureExistsPred2 (coreArithmeticDef_1100 K dep z) ((N : ℝ≥0) • G.wt dep s t) P E)
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.coreArithmeticDef_1504 52) :=
          mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.coreArithmeticDef_1504 52 := by
        have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        push_cast
        field_simp
  have hnorm : w.schemes_curves_eq_lem_2 = ProbabilityTheory.gaussianReal 0 (norm_integral_eq_of_measurable_lem w ^ 2).toNNReal :=
    matrix_eq_zero_lem_168.normal E _ _ hU hF
  set v : ℝ≥0 := (norm_integral_eq_of_measurable_lem w ^ 2).toNNReal with h_step_hyp_52626
  have core_arithmetic_eq_lem_15176 : K.lam ^ 2 / 12 ≤ (v : ℝ) := by
    have h_step_hyp_9926 : norm_integral_eq_of_measurable_lem w ^ 2 =
        ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * matrixMatrixDef_4 (MatrixLinearNs1586 dep) n K.S.κ x y * G.wt dep s t y := by
      rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266]
      exact matrix_eq_zero_lem_168.gram E _ _ _ hU hF
    obtain ⟨β, hβ⟩ := hw.2
    have hq4 := sum_le_lem_1342 (fun l => (hS.prop_fld_1332 l).2) K.S.κ K.S.prop_fld_2326 s t β hβ
    rw [h_step_hyp_52626, Real.coe_toNNReal _ (sq_nonneg _), h_step_hyp_9926]
    obtain ⟨linear_recurrence_eq_lem_486, -⟩ := hK.ackermannBound
    linarith
  have abs_sum_le_lem_246 : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) core_arithmetic_eq_lem_15176
  have h_lt_hyp_1372 : 0 < v := by exact_mod_cast abs_sum_le_lem_246
  have hsq : K.lam / 2 ≤ Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul abs_sum_le_lem_246.le]
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.pi_gt_three]
  have h_sqrt_le_hyp_24 : K.lam / 2 ≤ Real.sqrt (2 * Real.pi * v) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul abs_sum_le_lem_246.le]
    exact hsq
  have core_arithmetic_exists_lem_630 : y'.step ((l : ℝ) / N) = y.step l := by
    rw [h_step_hyp_8376, FilteredRingGrading.convex_measure_eq_lem_7182 (inv_ne_zero h_le_hyp_1950.ne')]
    congr 1
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    push_cast
    field_simp
  have hr := hK.convex_measure_lt_lem_126 35
  have hR := h_le_hyp_12420 _ (A.primeDef_126 P y') w v (K.coreArithmeticDef_1504 52) (K.coreArithmeticDef_1504 35) ((l : ℝ) / N) h_lt_hyp_1372 hr hnorm hd
  rw [ConvexMeasureReductionNs.convex_measure_eq_lem_2754, core_arithmetic_exists_lem_630] at hR
  have hshift : ConvexMeasureNs2062.convexMeasureDef_34 (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * h / K.lam := by
    refine (abs_le_lem_332 w _ _).trans ?_
    rw [h_step_hyp_50254 _ w v h_lt_hyp_1372 hnorm, h_step_hyp_50254 _ w v h_lt_hyp_1372 hnorm]
    refine (h_step_hyp_44056 _ _ _ (Real.sqrt_pos.2 abs_sum_le_lem_246)).trans ?_
    have hh : 0 ≤ h := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) val_fld_4140]
    nlinarith [mul_le_mul_of_nonneg_left hsq hh, mul_le_mul_of_nonneg_right hl val_fld_4140.le]
  have h_eq_hyp_4880 : K.coreArithmeticDef_1504 52 / K.coreArithmeticDef_1504 35 = 1 / (K.Q : ℝ) ^ 17 := by
    rw [div_eq_div_iff hr.ne' (hK.core_arithmetic_le_lem_4584 17).ne',
      ← hK.core_arithmetic_eq_lem_15244 (a := 17) (i := 35) (j := 52) rfl]
    ring
  have h_step_hyp_56404 : 2 * (K.coreArithmeticDef_1504 52 / K.coreArithmeticDef_1504 35) ^ 2 = 2 / (K.Q : ℝ) ^ 34 := by
    rw [h_eq_hyp_4880, div_pow, one_pow, ← pow_mul]
    ring
  have h_integral_hyp_2 : 2 * K.coreArithmeticDef_1504 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h_sqrt_le_hyp_24) (hK.core_arithmetic_le_lem_4584 35)]
    have h1 := hK.core_arithmetic_eq_lem_15244 (a := 35) (i := 0) (j := 35) rfl
    rw [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878] at h1
    linarith
  have h_step_hyp_47216 : 2 / (K.Q : ℝ) ^ 34 + 4 / (K.Q : ℝ) ^ 35 ≤ 1 / (K.Q : ℝ) ^ 32 := by
    have h32 := hK.core_arithmetic_le_lem_4584 32
    have h_eq_hyp_1734 : (K.Q : ℝ) ^ 34 = (K.Q : ℝ) ^ 2 * (K.Q : ℝ) ^ 32 := by ring
    have h_eq_hyp_7240 : (K.Q : ℝ) ^ 35 = (K.Q : ℝ) ^ 3 * (K.Q : ℝ) ^ 32 := by ring
    have h_le_hyp_5894 : (10000 : ℝ) ≤ (K.Q : ℝ) ^ 2 :=
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) * K.Q := mul_le_mul hK.core_arithmetic_le_lem_2252 hK.core_arithmetic_le_lem_2252 (by norm_num) hK.core_arithmetic_le_lem_6550.le
        _ = (K.Q : ℝ) ^ 2 := by ring
    have h_le_hyp_13352 : (1000000 : ℝ) ≤ (K.Q : ℝ) ^ 3 :=
      calc (1000000 : ℝ) = 10000 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) ^ 2 * K.Q := mul_le_mul h_le_hyp_5894 hK.core_arithmetic_le_lem_2252 (by norm_num) (by positivity)
        _ = (K.Q : ℝ) ^ 3 := by ring
    rw [h_eq_hyp_1734, h_eq_hyp_7240, ← div_div, ← div_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ h32.le
    have : 2 / (K.Q : ℝ) ^ 2 ≤ 2 / 10000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_le_hyp_5894
    have : 4 / (K.Q : ℝ) ^ 3 ≤ 4 / 1000000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_le_hyp_13352
    linarith
  change ConvexMeasureNs2062.convexMeasureDef_34 (A.zmodZmodDef P (y.step l)) (w.step b) ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam
  calc ConvexMeasureNs2062.convexMeasureDef_34 (A.zmodZmodDef P (y.step l)) (w.step b)
      ≤ ConvexMeasureNs2062.convexMeasureDef_34 (A.zmodZmodDef P (y.step l)) (w.step ((l : ℝ) / N)) +
          ConvexMeasureNs2062.convexMeasureDef_34 (w.step ((l : ℝ) / N)) (w.step b) :=
        ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam := by linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
