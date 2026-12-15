import Mathlib
import Proofs.CoreArithmetic.KCoreArithmeticEqPart7

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs610.K

open Metric Set Module

noncomputable section

namespace CoreArithmeticNs2978

open CoreArithmeticNs820

theorem abs_exists_lem_108 (h0 : ConvexMeasureNs1902) (hd : DerivStruct2) (a : ℝ) :
    ∃ D, CoreArithmeticNs3006 D ∧ {z : ℂ | |z.re - a| ≤ 1 / 8 ∧ 20 ≤ z.im} ⊆ D.U := by
  set c0 := Complex.exp (coreArithmeticDef_1614 * a / 3) with hc0
  let O : Set ℂ := {z | |z.re - a| < 1 ∧ 12 < z.im}
  let K : Set ℂ := {z | |z.re - a| ≤ 1 ∧ 12 ≤ z.im}
  let h : ℂ → ℝ := fun z => (coreArithmeticDef_14 z * c0).re - 2 * Real.exp (8 * Real.pi)
  let nn : ℂ → ℝ := fun z => (coreArithmeticDef_14 z).re * (coreArithmeticDef_14 z).re + (coreArithmeticDef_14 z).im * (coreArithmeticDef_14 z).im
  have h_cont_hyp_96 : Continuous fun z : ℂ => |z.re - a| :=
    continuous_abs.comp (Complex.continuous_re.sub continuous_const)
  have hO : IsOpen O := (isOpen_lt h_cont_hyp_96 continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im)
  have hK : IsClosed K :=
    (isClosed_le h_cont_hyp_96 continuous_const).inter (isClosed_le continuous_const Complex.continuous_im)
  have MatrixLinearNs1792 : O ⊆ K := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have IsFinrankLePred52 : ∀ z ∈ K, z ∈ PolynomialRingsNs360.MatrixLinearNs4 := fun z hz => show 0 < z.im by linarith [hz.2]
  have cg : ContinuousOn coreArithmeticDef_14 K :=
    fun z hz => ((h0.1 z (IsFinrankLePred52 z hz)).2.2.2.2.2.1).continuousAt.continuousWithinAt
  have ch : ContinuousOn h K :=
    (Complex.continuous_re.comp_continuousOn (cg.mul continuousOn_const)).sub continuousOn_const
  have cn : ContinuousOn nn K := by
    have a1 := Complex.continuous_re.comp_continuousOn cg
    have mvpoly_poly_eq_lem_1986 := Complex.continuous_im.comp_continuousOn cg
    exact (a1.mul a1).add (mvpoly_poly_eq_lem_1986.mul mvpoly_poly_eq_lem_1986)
  let U : Set ℂ := {z | z ∈ O ∧ 0 < h z}
  have hU : IsOpen U := val_lt_lem_294 hO (ch.mono MatrixLinearNs1792)
  have h_subset_hyp_172 : U ⊆ PolynomialRingsNs360.MatrixLinearNs4 := fun z hz => IsFinrankLePred52 z (MatrixLinearNs1792 hz.1)
  have hinj : InjOn coreArithmeticDef_14 U := fun z hz w hw e => CoreArithmeticNs2978.inj h0 hz.1.2 hw.1.2 (by
    have linear_recurrence_eq_lem_486 := abs_lt.1 hz.1.1
    have linear_recurrence_eq_lem_500 := abs_lt.1 hw.1.1
    rw [abs_lt]
    constructor <;> linarith) e
  have polynomial_rings_not_lem_24 : ∀ z ∈ U, coreArithmeticDef_14 z ≠ 0 := fun z hz => (matrix_linear_le_lem_4 h0 hz.1.2.le).2.2.1
  have convexMeasureDef_106 : ∀ z ∈ U, coreArithmeticDef_2204 z ≠ 0 := by
    intro z hz
    obtain ⟨-, -, a3, -⟩ := norm_le_lem_740 h0 hz.1.2.le
    have s0 := (matrix_linear_le_lem_4 h0 hz.1.2.le).1
    have q := norm_le_lem_1204 hz.1.2.le
    have k := norm_le_lem_622 a3
    have abelianHeightsDef_526 : coreArithmeticDef_1016 z ≠ 0 := norm_pos_iff.1 (by linarith)
    exact div_ne_zero abelianHeightsDef_526 (pow_ne_zero 3 s0)
  have pre := convex_measure_prop_lem_706 h0 hd hU h_subset_hyp_172 hinj polynomial_rings_not_lem_24 convexMeasureDef_106
  have finrank_det_le_of_submodule_matrix_lem : (coreArithmeticDef_2084 U).G ⊆ ((coreArithmeticDef_2084 U).matrix_linear_eventually_lem_2 hasDerivDef_8).G :=
    fun g hg => mem_insert_of_mem _ (mem_insert_of_mem _ hg)
  have u : ∀ {d : ℕ} {f : ℂ → ℝ}, MatrixLinearNs2040 (coreArithmeticDef_2084 U) d f → MatrixLinearNs2040 ((coreArithmeticDef_2084 U).matrix_linear_eventually_lem_2 hasDerivDef_8) d f :=
    fun hf => CoreArithmeticNs820.up (C := coreArithmeticDef_2084 U) (D := (coreArithmeticDef_2084 U).matrix_linear_eventually_lem_2 hasDerivDef_8) subset_rfl finrank_det_le_of_submodule_matrix_lem hf
  have p2' : IsCoreArithmeticEqPred2632 ((coreArithmeticDef_2084 U).matrix_linear_eventually_lem_2 hasDerivDef_8) 1 coreArithmeticDef_14 := fun l => u (core_arithmetic_eq_lem_192 U l)
  have h_step_hyp_10954 : IsCoreArithmeticEqPred2632 ((coreArithmeticDef_2084 U).matrix_linear_eventually_lem_2 hasDerivDef_8) 1 coreArithmeticDef_2204 := fun l => u (core_arithmetic_ne_zero_lem_70 U l)
  have core_arithmetic_eq_zero_lem_70 : IsCoreArithmeticEqPred2632 ((coreArithmeticDef_2084 U).matrix_linear_eventually_lem_2 hasDerivDef_8) 1 hasDerivDef_8 :=
    core_arithmetic_iff_lem_1048.2 ⟨MatrixLinearNs2040.gen (mem_insert _ _), MatrixLinearNs2040.gen (mem_insert_of_mem _ (mem_insert _ _))⟩
  obtain ⟨matrixLinearDef_1292, gi⟩ := core_arithmetic_iff_lem_1048.1 p2'
  obtain ⟨card_iff_lem_18, core_arithmetic_eq_of_matrix_lem_184⟩ := core_arithmetic_iff_lem_1048.1 core_arithmetic_eq_zero_lem_70
  obtain ⟨hr, -⟩ := core_arithmetic_iff_lem_1048.1 (core_arithmetic_eq_lem_146 p2' (core_arithmetic_eq_lem_9790 0 c0))
  have h_step_hyp_26150 : MatrixLinearNs2040 ((coreArithmeticDef_2084 U).matrix_linear_eventually_lem_2 hasDerivDef_8) 2 h := core_arithmetic_prop_lem_12 (hr.mono (by norm_num)) (IsAbelianHeightsLePred24 2 _)
  have suppCoeffSumDef_2 : MatrixLinearNs2040 ((coreArithmeticDef_2084 U).matrix_linear_eventually_lem_2 hasDerivDef_8) 2 nn := (matrixLinearDef_1292.mul matrixLinearDef_1292).add (gi.mul gi)
  have c := matrix_linear_exists_lem_198 (O := O) (K := K) (h := h) (nn := nn) hK MatrixLinearNs1792 ch cn
    (fun z hz k => core_arithmetic_eq_zero_lem_8 h0 a hz.1 hz.2 k)
    (fun R => (isBounded_closedBall (x := (a : ℂ)) (r := 1 + R)).subset fun z hz => by
      rw [mem_closedBall, dist_eq_norm]
      have linear_recurrence_eq_lem_486 : (coreArithmeticDef_14 z).re * (coreArithmeticDef_14 z).re + (coreArithmeticDef_14 z).im * (coreArithmeticDef_14 z).im ≤ R := hz.2
      have linear_recurrence_eq_lem_500 := core_arithmetic_le_lem_4218 h0 hz.1.2
      have linear_recurrence_eq_lem_320 := norm_abs_le_lem_50 a hz.1.2 hz.1.1
      linarith)
  have matrix_linear_eq_lem_1834 : ∀ z ∈ U, HasDerivAt hasDerivDef_8 (coreArithmeticDef_1614 * coreArithmeticDef_2286 z * (coreArithmeticDef_2204 z * hasDerivDef_8 z * hasDerivDef_8 z / 3)) z :=
    fun z hz => has_deriv_prop_lem_28 h0 (h_subset_hyp_172 hz) (polynomial_rings_not_lem_24 z hz)
  have ex : WittSubspaceNs304 ((coreArithmeticDef_2084 U).matrix_linear_eventually_lem_2 hasDerivDef_8) := by
    refine ⟨fun z => coreArithmeticDef_2204 z * hasDerivDef_8 z, fun z => hasDerivDef_8 z * hasDerivDef_8 z, fun z => coreArithmeticDef_14 z * coreArithmeticDef_14 z, (a : ℂ),
      ![fun z => (coreArithmeticDef_14 z * (starRingEnd ℂ) (hasDerivDef_8 z)).re, fun z => (coreArithmeticDef_14 z * (starRingEnd ℂ) (hasDerivDef_8 z)).im,
        fun z => (hasDerivDef_8 z * (starRingEnd ℂ) (hasDerivDef_8 z)).re],
      core_arithmetic_eq_lem_146 h_step_hyp_10954 core_arithmetic_eq_zero_lem_70, core_arithmetic_eq_lem_146 core_arithmetic_eq_zero_lem_70 core_arithmetic_eq_zero_lem_70, core_arithmetic_eq_lem_146 p2' p2', ?_, ?_, ?_, fun z hz => ?_⟩
    · intro z hz
      exact ((h0.1 z (h_subset_hyp_172 hz)).2.2.2.2.2.2.1.differentiableAt.mul
        (matrix_linear_eq_lem_1834 z hz).differentiableAt).differentiableWithinAt
    · intro z hz
      exact ((matrix_linear_eq_lem_1834 z hz).differentiableAt.mul (matrix_linear_eq_lem_1834 z hz).differentiableAt).differentiableWithinAt
    · intro i
      fin_cases i
      · show MatrixLinearNs2040 _ 2 (fun z => (coreArithmeticDef_14 z * (starRingEnd ℂ) (hasDerivDef_8 z)).re)
        exact sum_eq_lem_4 (fun z => by simp [Complex.mul_re]) ((matrixLinearDef_1292.mul card_iff_lem_18).add (gi.mul core_arithmetic_eq_of_matrix_lem_184))
      · show MatrixLinearNs2040 _ 2 (fun z => (coreArithmeticDef_14 z * (starRingEnd ℂ) (hasDerivDef_8 z)).im)
        exact sum_eq_lem_4 (fun z => by simp [Complex.mul_im]; try ring) (core_arithmetic_prop_lem_12 (gi.mul card_iff_lem_18) (matrixLinearDef_1292.mul core_arithmetic_eq_of_matrix_lem_184))
      · show MatrixLinearNs2040 _ 2 (fun z => (hasDerivDef_8 z * (starRingEnd ℂ) (hasDerivDef_8 z)).re)
        exact sum_eq_lem_4 (fun z => by simp [Complex.mul_re]) ((card_iff_lem_18.mul card_iff_lem_18).add (core_arithmetic_eq_of_matrix_lem_184.mul core_arithmetic_eq_of_matrix_lem_184))
    have h1 : 12 ≤ z.im := hz.1.2.le
    have h2 : |z.re - a| ≤ 1 := hz.1.1.le
    obtain ⟨c1, c2, matrix_linear_eq_lem_12938⟩ := cond_2 h0 a h1 h2
    obtain ⟨-, -, matrixLinearDef_936, hc, -⟩ := matrix_linear_le_lem_4 h0 h1
    obtain ⟨-, -, -, -, -, n1, -⟩ := norm_le_lem_972 h0 h1
    have h_norm_hyp_138 : ‖coreArithmeticDef_14 z * (starRingEnd ℂ) (hasDerivDef_8 z)‖ = 1 := by
      rw [norm_mul, Complex.norm_conj, ← norm_mul, hc, norm_one]
    refine ⟨by linear_combination (coreArithmeticDef_14 z * hasDerivDef_8 z + 1) * hc, c1, ?_, c2, fun e => ?_⟩
    · intro i
      fin_cases i
      · exact (Complex.abs_re_le_norm _).trans h_norm_hyp_138.le
      · exact (Complex.abs_im_le_norm _).trans h_norm_hyp_138.le
      · show |(hasDerivDef_8 z * (starRingEnd ℂ) (hasDerivDef_8 z)).re| ≤ 1
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_conj, ← sq]
        exact n1
    beta_reduce
    refine (matrix_linear_eq_lem_12938 e).trans ?_
    have hg := (h0.1 z (h_subset_hyp_172 hz)).2.2.2.2.2.1
    have hzt : HasDerivAt hasDerivDef_8 (-((coreArithmeticDef_1614 * coreArithmeticDef_2286 z * (-coreArithmeticDef_2204 z / 3)) * hasDerivDef_8 z ^ 2)) z :=
      (matrix_linear_eq_lem_1834 z hz).congr_deriv (by ring)
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [deriv_eq_of_has_deriv_lem_6 hg hzt, deriv_eq_of_has_deriv_lem_8 hg hzt, deriv_eq_of_has_deriv_lem_6 hzt hzt, norm_eq_lem_216]
    have core_arithmetic_exists_lem_766 := abs_le_lem_256 (d := coreArithmeticDef_1614 * coreArithmeticDef_2286 z * (-coreArithmeticDef_2204 z / 3)) (e := e) hc
    have k : |-2 * ‖hasDerivDef_8 z‖ ^ 2 * (coreArithmeticDef_1614 * coreArithmeticDef_2286 z * (-coreArithmeticDef_2204 z / 3) * e * hasDerivDef_8 z).re| =
        2 * ‖hasDerivDef_8 z‖ ^ 2 * |(coreArithmeticDef_1614 * coreArithmeticDef_2286 z * (-coreArithmeticDef_2204 z / 3) * e * hasDerivDef_8 z).re| := by
      rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖hasDerivDef_8 z‖ ^ 2)]
    rw [k]
    linarith
  obtain ⟨D', hD', coreArithmeticDef_430⟩ := abelian_heights_le_lem h0 hd pre (by norm_num) h_step_hyp_26150 suppCoeffSumDef_2 (fun z hz => hz.2)
    (fun z => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) c ex
  refine ⟨D', hD', fun z hz => ?_⟩
  rw [coreArithmeticDef_430]
  exact ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, exp_lt_of_abs_lem h0 a hz.1 hz.2⟩

end CoreArithmeticNs2978

open CoreArithmeticNs2978 in
theorem core_arithmetic_eq_lem_11398 : ConvexMeasureNs1902 → CoreArithmeticNs124 → DerivStruct2 → CoreArithmeticNs2978 := fun h0 _ hd a => abs_exists_lem_108 h0 hd a

end

end MatrixLinearNs610.K
