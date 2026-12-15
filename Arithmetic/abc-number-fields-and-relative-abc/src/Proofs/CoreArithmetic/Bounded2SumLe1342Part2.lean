import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart4
import Proofs.CoreArithmetic.CoreArithmeticNs908CoreArithmeticEqPart4
import Proofs.CoreArithmetic.GWeightsAbsLt466

section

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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70

private theorem core_arithmetic_le_lem_4666 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (a a' b b' : L) :
    ConvexMeasureNs2062.convexMeasureDef_34 (a ⊔ a') (b ⊔ b') ≤ ConvexMeasureNs2062.convexMeasureDef_34 a b + ConvexMeasureNs2062.convexMeasureDef_34 a' b' := by
  have right := ConvexMeasureNs2062.convex_measure_le_lem_3904 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (a ⊔ a') (b ⊔ a') (b ⊔ b'), ConvexMeasureNs2062.convex_measure_le_lem_3904 a b a']

private theorem core_arithmetic_le_lem_4044 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (a a' b b' : L) :
    ConvexMeasureNs2062.convexMeasureDef_34 (a ⊓ a') (b ⊓ b') ≤ ConvexMeasureNs2062.convexMeasureDef_34 a b + ConvexMeasureNs2062.convexMeasureDef_34 a' b' := by
  have right := ConvexMeasureNs2062.mono_le_lem_122 a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (a ⊓ a') (b ⊓ a') (b ⊓ b'), ConvexMeasureNs2062.mono_le_lem_122 a b a']

private theorem core_arithmetic_le_lem_3588 {A : ConvexMeasureReductionNs} {n : ℕ} {K : CoreArithmeticNs104 A n} (hK : K.CoreArithmeticNs1444) {c c' : ℕ} {X : ℝ}
    (hX : X ≤ ((c : ℝ) + c') * K.D₀) (hcc : c + c' ≤ K.Q ^ 9) :
    2 * X / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have h_step_hyp_39990 : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hcc
  have hD := hK.core_arithmetic_le_lem_4090
  have hq := hK.core_arithmetic_le_lem_4584 60
  have h_eq_hyp_32 := hK.witt_subspace_le_of_submodule_lem_4 (i := 9) (j := 20) (by norm_num)
  have h_eq_hyp_8068 := (hK.core_arithmetic_le_lem_4584 9).le
  have e1 : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.μ / (K.Q : ℝ) ^ 60 :=
    calc (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ := hK.core_arithmetic_le_lem_820
      _ ≤ 1 / (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hK.tr.2 hK.core_arithmetic_le_lem_5734
      _ = K.μ / (K.Q : ℝ) ^ 60 := by ring
  have e2 : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ := (le_div_iff₀ hq).1 e1
  have matrix_linear_eq_lem_9940 : 2 * X ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    have matrix_linear_eq_lem_662 : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hD.le
    linarith
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right matrix_linear_eq_lem_9940 hq.le).trans e2

theorem core_arithmetic_eq_lem_23112 : IsCoreArithmeticEqPred1880 := by
  intro val_fld_2900 A n ι _ _ K dep τ a hK _ T T' U U' ϱ h_step_hyp_29182 c c' hT
  have convexMeasureDef_102 := val_fld_2900 K.S
  obtain ⟨h_mem_hyp_3980, deriv_coeff_nat_deg_le_lem_2, matrix_linear_ne_zero_lem_350⟩ := hT
  have hD := hK.core_arithmetic_le_lem_4090
  have hμ := hK.core_arithmetic_le_lem_5734
  refine ⟨fun h_lt_hyp_82 hc => ?_, fun hT' hcc => ?_⟩
  · have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
    exact ⟨h_mem_hyp_3980, deriv_coeff_nat_deg_le_lem_2.trans (mul_le_mul_of_nonneg_right hc' hD.le),
      convexMeasureDef_102.mono matrix_linear_ne_zero_lem_350 (mul_le_mul_of_nonneg_right hc' hμ) fun P _ hP E hE => (hP E hE).trans h_lt_hyp_82⟩
  obtain ⟨h_step_hyp_23780, h_step_hyp_53506, h_step_hyp_6138⟩ := hT'
  obtain ⟨hsum, hsup, hinf, bsup, h_step_hyp_13474⟩ := K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.box.sup T T' h_mem_hyp_3980 h_step_hyp_23780
  have hε : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 60 := by
    have := hK.core_arithmetic_le_lem_4584 60
    positivity
  have hX : 4 - A.deg_ne_lem T - A.deg_ne_lem T' ≤ ((c : ℝ) + c') * K.D₀ := by linarith
  have h_card_hyp_132 := core_arithmetic_le_lem_3588 hK hX hcc
  have count : (c : ℝ) * K.μ + c' * K.μ + 2 * (4 - A.deg_ne_lem T - A.deg_ne_lem T') / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast
    linarith
  have h_eq_hyp_7584 := convexMeasureDef_102.and (convexMeasureDef_102.and matrix_linear_ne_zero_lem_350 h_step_hyp_6138) (convexMeasureDef_102.prop_fld_698 bsup hsum hε)
  have h_eq_hyp_5426 := convexMeasureDef_102.and (convexMeasureDef_102.and matrix_linear_ne_zero_lem_350 h_step_hyp_6138) (convexMeasureDef_102.prop_fld_698 h_step_hyp_13474 hsum hε)
  refine ⟨⟨ConvexMeasureReductionNs.convex_measure_eq_lem_6516 h_mem_hyp_3980 h_step_hyp_23780, ?_, convexMeasureDef_102.mono h_eq_hyp_7584 count fun P _ hP E hE => ?_⟩,
    ⟨ConvexMeasureReductionNs.convex_measure_eq_lem_690 h_mem_hyp_3980 h_step_hyp_23780, ?_, convexMeasureDef_102.mono h_eq_hyp_5426 count fun P _ hP E hE => ?_⟩⟩
  · push_cast
    linarith
  · linarith [core_arithmetic_le_lem_4666 (A.zmodZmodDef P T) (A.zmodZmodDef P T') (U P E) (U' P E),
      ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (A.zmodZmodDef P (T ⊔ T')) (A.zmodZmodDef P T ⊔ A.zmodZmodDef P T') (U P E ⊔ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]
  · push_cast
    linarith
  · linarith [core_arithmetic_le_lem_4044 (A.zmodZmodDef P T) (A.zmodZmodDef P T') (U P E) (U' P E),
      ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (A.zmodZmodDef P (T ⊓ T')) (A.zmodZmodDef P T ⊓ A.zmodZmodDef P T') (U P E ⊓ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20 IsCoreArithmeticExistsPred358)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

variable {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 A n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem core_arithmetic_prop_lem_3822 (hR : WittSubspaceNs928) (hF : CombinatoricsGraphNs776) {a : CoreArithmeticLawsNs2 K dep τ} (hK : K.CoreArithmeticNs1444)
    (V : a.CoreArithmeticLawsNs8) {g : SchemesCurvesNs400} {z : ι → K.C → ℤ} {s t : WittSubspaceNs122 dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : MatrixLinearNs2764 (convexMeasureDef_90 g a.F) (matrix_linear_exists_lem_20 (coreArithmeticDef_356 K dep z) a.F) K.π) :
    K.CoreArithmeticNs3162 a.F (coreArithmeticDef_1100 K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.coreArithmeticDef_1504 52)
      90 1 := by
  obtain ⟨h₀, -, -, analyticMatrixDef, -⟩ := (hF K).2 dep z 0
  rw [h₀, zero_add] at analyticMatrixDef
  have h_step_hyp_20590 : MatrixLinearNs2764 (convexMeasureDef_90 g a.F) (matrix_linear_exists_lem_20 (coreArithmeticDef_356 K dep z) a.F) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have h₁ := (hR K hK a.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep))).carry a.F (coreArithmeticDef_356 K dep z) (coreArithmeticDef_1100 K dep z) g
    (G.wt dep s t) (V.x s t) (K.coreArithmeticDef_1504 60) 99 1 1 a.val_fld_160.1 h_step_hyp_20590 analyticMatrixDef (V.rep s t hst).2.1
  have h₂ := (hR K hK a.F (coreArithmeticDef_1100 K dep z)).mono _ _ _ _ _ 90 _ 1 h₁
    (hK.convex_measure_le_lem_3740 (i := 52) (j := 60) (by norm_num)) (by norm_num) le_rfl
  simpa using h₂

private theorem core_arithmetic_prop_lem_2328 (hS : IsAbsLePred196) {a : CoreArithmeticLawsNs2 K dep τ} (hK : K.CoreArithmeticNs1444)
    (h_eq_hyp_9522 : WittSubspaceNs8 K dep τ) (V : a.CoreArithmeticLawsNs8) {g : SchemesCurvesNs400} {z : ι → K.C → ℤ} {s t : WittSubspaceNs122 dep → ℝ≥0} (l : ℤ)
    (hw : IsCoreArithmeticExistsPred358 s t)
    (h : K.CoreArithmeticNs3162 a.F (coreArithmeticDef_1100 K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t)
      ((1 : ℕ) * K.coreArithmeticDef_1504 52) 90 1) :
    a.MatrixLinearNs310 (A.convexMeasureDef_344 g ((V.x s t).step l)) (abs_sum_eq_lem_10 K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 := by
  have h₁ := hS a hK h_eq_hyp_9522 1 1 z s t (g • V.x s t) l (l : ℝ) 0 one_pos hw h (by simp)
  have e : (1 / (K.Q : ℝ) ^ 32 + 2 * 0 / K.lam) = 1 / (K.Q : ℝ) ^ 32 := by simp
  rw [e] at h₁
  exact h₁

theorem core_arithmetic_le_lem_4328 : IsCoreArithmeticEqPred2378 := by
  intro hR hF hP hS hO A n ι _ _ K dep τ a hK h_eq_hyp_9522 V
  have IsSumEqZeroPred6 : ∀ (g : SchemesCurvesNs400) z s t (l : ℤ), IsCoreArithmeticExistsPred358 s t →
      MatrixLinearNs2764 (convexMeasureDef_90 g a.F) (matrix_linear_exists_lem_20 (coreArithmeticDef_356 K dep z) a.F) K.π →
      a.MatrixLinearNs310 (A.convexMeasureDef_344 g ((V.x s t).step l)) (abs_sum_eq_lem_10 K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      (s ≤ t → a.MatrixLinearNs310 (A.convexMeasureDef_344 g ((V.x s t).step l)) (abs_sum_eq_lem_10 K 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3) := by
    intro g z s t l hw hoff
    have hrp := core_arithmetic_prop_lem_3822 hR hF hK V hw.1 hoff
    refine ⟨core_arithmetic_prop_lem_2328 hS hK h_eq_hyp_9522 V l hw hrp, fun hle => core_arithmetic_prop_lem_2328 hS hK h_eq_hyp_9522 V l hw ?_⟩
    exact hP K hK a.F z 0 s t _ _ _ _ _ (fun β => Or.inl (hle β)) hrp
  have hadm : ∀ x, a.ConvexMeasureSitesNs2 x → IsExpAbsLePred8 K a.q a.CombinatoricsGraphNs978 2 x.y := fun x hx l I =>
    (hx.1 l I).trans (by gcongr; norm_num)
  refine ⟨IsSumEqZeroPred6, fun x hx => ⟨(IsSumEqZeroPred6 (a.mv x.y) x.y x.s x.t _ hx.2 (a.prop_fld_1470 x.y (hadm x hx))).1,
    ?_⟩⟩
  have hrp := core_arithmetic_prop_lem_3822 hR hF hK V hx.2.1 (a.prop_fld_1470 x.y (hadm x hx))
  have h_le_hyp_860 := V.coreArithmeticDef_804 x.s x.t x.β
  have hb : |((V.core_arithmetic_eq_of_matrix_lem_476 x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.sig| ≤ 2 * K.coreArithmeticDef_1504 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [h_le_hyp_860.1, h_le_hyp_860.2]
  have h₁ := hS a hK h_eq_hyp_9522 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2 hrp hb
  have e : 2 * (2 * K.coreArithmeticDef_1504 4) / K.lam = 4 / (K.Q : ℝ) ^ 4 := by
    rw [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790]
    field_simp [hK.tendsto_eventually_lem_46.ne', (hK.core_arithmetic_le_lem_4584 4).ne']
    ring
  have h32 : 1 / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.core_arithmetic_le_lem_4584 4) (hK.core_arithmetic_le_lem_48 (by norm_num))
  have hle : 1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.coreArithmeticDef_1504 4) / K.lam ≤ 5 / (K.Q : ℝ) ^ 4 := by
    rw [e]
    have : 1 / (K.Q : ℝ) ^ 4 + 4 / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 := by ring
    linarith
  exact (hO a hK h_eq_hyp_9522 _ (V.val x) _ (V.coreArithmeticDef_826 x) _ _ _ _ h₁).1 hle le_rfl

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

namespace CoreArithmeticNs964

theorem core_arithmetic_le_lem_1580 (A : ConvexMeasureReductionNs) (T : A.M.Sub Unit) : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 ≤ 1 := by
  have hm : PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 := A.mass_2
  have h₁ := FilteredRingGrading.matrix_linear_le_lem_668 hm (FilteredRingGrading.propIndicator T)
  have h₂ : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator T) ^ 2 ≤ 1 := (FilteredRingGrading.integral_eq_lem_300 T).trans_le ((FilteredRingGrading.convex_measure_le_lem_156 T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (convex_measure_eq_zero_lem_728 _)).1 h₂)

theorem core_arithmetic_prop_of_prime_lem_36 {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : CoreArithmeticLawsNs2 K dep τ) {z : ι → K.C → ℤ} (hz : a.ConvexMeasureNs1540 z) :
    IsExpAbsLePred8 K a.q a.CombinatoricsGraphNs978 2 z := fun l I =>
  (hz l I).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end CoreArithmeticNs964

open CoreArithmeticNs964

theorem core_arithmetic_eq_lem_6426 : IsCoreArithmeticEqPred1868 := by
  intro val_fld_3890 core_arithmetic_eq_lem_6156 val_fld_6054 val_fld_6156 A n ι _ _ K dep τ a hK hS V z x hz hx log_height_finrank_log_le_lem_8
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := core_arithmetic_eq_lem_6156 K hK
  have matrix_linear_exists_lem_1506 := val_fld_3890 K.S a.F
  obtain ⟨h_step_hyp_38392, IsPolyCoeffNatDegLePred6, h_eq_hyp_2968⟩ := val_fld_6156 a hK hS V x hx log_height_finrank_log_le_lem_8
  have h_step_hyp_22672 : K.CoreArithmeticNs2922 (((1 : ℕ) : ℝ≥0) • FilteredRingGrading.propIndicator (x.eval V.val)) :=
    (witt_subspace_eq_of_mvpoly_poly_lem_350.ind 1 _ 0 h_step_hyp_38392 IsPolyCoeffNatDegLePred6 hK.convex_measure_le_lem_3906 (witt_subspace_eq_of_mvpoly_poly_lem_350.mono 0 1 0 witt_subspace_eq_of_mvpoly_poly_lem_350.zero zero_le_one)).1
  have h_cont_hyp_126 := witt_subspace_eq_of_mvpoly_poly_lem_350.mv (a.mv z)⁻¹ _ h_step_hyp_22672.1
  have hmid := h_cont_hyp_126.2.2.2.2 h_step_hyp_22672
  have hinv := ((val_fld_6054 K).2 dep z 0).2.2.1
  have h_eq_hyp_158 := ((val_fld_6054 K).2 dep (-z) 0).2.2.2.1.1
  have h_step_hyp_33602 : K.S.IsMvpolyPolyPropPred200 a.F (((1 : ℕ) : ℝ≥0) • FilteredRingGrading.propIndicator (x.eval V.val))
      (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π + K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    matrix_linear_exists_lem_1506.mono _ _ _ _ _ _ _ (h_eq_hyp_2968 1) le_rfl (by linarith [hK.normDef_24.1])
      (mul_le_mul_of_nonneg_right (hK.core_arithmetic_le_lem_48 (by norm_num)) hK.core_arithmetic_le_lem_5734)
  have h_coeff_eq_hyp_48 := matrix_linear_exists_lem_1506.move (coreArithmeticDef_356 K dep z) (coreArithmeticDef_356 K dep (-z)) (a.mv z) _ _ _ _ _ a.val_fld_160.1
    (a.prop_fld_1470 z (core_arithmetic_prop_of_prime_lem_36 a hz)) h_eq_hyp_158 hinv h_step_hyp_33602
  have htop := a.top _ _ hmid (by positivity) h_coeff_eq_hyp_48
  have hvol : (A.mvpoly_poly_coeff_ne_zero_lem a.q).convex_measure_eq_lem_7024 (a.mv z • a.Λ) = 0 := (A.witt_subspace_eq_lem_2598 a.q (a.mv z) a.Λ).1.trans a.convex_measure_eq_lem_7024
  have h₃ := K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.twist.ind a.q (a.mv z • a.Λ) (x.eval V.val) ((1 : ℕ) : ℝ≥0) hvol
  have h₁ := (K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.twist.inv a.q (a.mv z) a.Λ).2 _ hmid.1
  rw [smul_inv_smul, h₃] at h₁
  have hΨ : a.coreArithmeticDef_44 z (x.eval V.val) =
      -A.logPrimeDef_12 a.q a.Λ ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • FilteredRingGrading.propIndicator (x.eval V.val)) := by
    rw [← h₁]
    simp [CoreArithmeticLawsNs2.coreArithmeticDef_44]
  have hn : norm_integral_eq_of_measurable_lem ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • FilteredRingGrading.propIndicator (x.eval V.val)).matrix_linear_eq_lem_3254 ≤ 1 := by
    rw [h_cont_hyp_126.2.1, FilteredRingGrading.abs_eq_lem_792, convex_measure_eq_lem_6884]
    simpa using core_arithmetic_le_lem_1580 A (x.eval V.val)
  have matrix_eq_zero_lem_168 := hK.core_arithmetic_le_lem_4924
  have e₁ : K.coreArithmeticDef_1504 10 * K.J * norm_integral_eq_of_measurable_lem ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • FilteredRingGrading.propIndicator (x.eval V.val)).matrix_linear_eq_lem_3254 ≤
      K.coreArithmeticDef_1504 10 * K.J := mul_le_of_le_one_right (mul_nonneg (hK.convex_measure_lt_lem_126 10).le matrix_eq_zero_lem_168.le) hn
  have e₂ : (K.Q : ℝ) ^ 11 * K.lam * K.J * (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) = K.coreArithmeticDef_1504 4 * K.J := by
    have := hK.core_arithmetic_le_lem_4584 15
    have := hK.core_arithmetic_le_lem_4584 4
    simp only [CoreArithmeticNs104.coreArithmeticDef_1504, CoreArithmeticNs104.lam, Nat.cast_one]
    field_simp
  have e₃ : K.coreArithmeticDef_1504 10 + K.coreArithmeticDef_1504 4 + K.coreArithmeticDef_1504 40 ≤ K.coreArithmeticDef_1504 2 := by
    linarith [hK.convex_measure_le_lem_3740 (i := 3) (j := 10) (by norm_num), hK.convex_measure_le_lem_3740 (i := 3) (j := 4) (by norm_num),
      hK.convex_measure_le_lem_3740 (i := 3) (j := 40) (by norm_num), hK.core_arithmetic_le_lem_574 (i := 2) (j := 3) (by norm_num),
      hK.convex_measure_lt_lem_126 3]
  have e₄ := mul_le_mul_of_nonneg_right e₃ matrix_eq_zero_lem_168.le
  rw [hΨ]
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end
