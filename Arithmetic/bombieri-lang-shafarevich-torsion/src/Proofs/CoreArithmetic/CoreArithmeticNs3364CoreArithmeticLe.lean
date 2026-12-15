import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34

theorem core_arithmetic_le_of_prime_lem_60 {A : MatrixLinearNs110} (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.pl q).nu_2 ((m : ℝ≥0) • x)) ((A.pl q).nu_2 ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.pl q).abs_eq_zero_lem_218 _ _).1.trans ?_
  rw [FilteredRingGrading.abs_eq_lem_792, FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (FilteredRingGrading.abs_le_lem_1176 (A.pl q).convex_measure_eq_lem_1214 x y) (Nat.cast_nonneg m)

theorem core_arithmetic_eq_lem_21666 {A : MatrixLinearNs110} {k : ℕ} (hk : k ≠ 0) (x z : A.M.F) :
    dist x ((k : ℝ≥0)⁻¹ • z) = (k : ℝ)⁻¹ * dist ((k : ℝ≥0) • x) z := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_inv, NNReal.coe_natCast]

theorem core_arithmetic_le_lem_3558 {A : MatrixLinearNs110} {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) : dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [core_arithmetic_eq_lem_21666 (by omega) x z, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul schemes_curves_mem_lem_272 he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

theorem core_arithmetic_eq_lem_7390 : IsCoreArithmeticEqPred2618 := by
  intro core_arithmetic_prop_lem_3032 val_fld_5506 val_fld_4764 val_fld_2834 A d n K hK σ _ _ Z z α γ a y hc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h_step_hyp_3674, convex_measure_eq_lem_704⟩ := core_arithmetic_prop_lem_3032.var
  have hN := hK.num
  obtain ⟨h, h_step_hyp_29856, h_step_hyp_55342⟩ := hK.step Z z α γ a y hc
  obtain ⟨B, hB, h_step_hyp_55342⟩ := h_step_hyp_55342
  refine ⟨B, hB, fun q hqW h_step_hyp_45578 m val_fld_2332 matrix_eq_zero_lem_168 => ?_⟩
  have core_arithmetic_exists_lem_630 := h_step_hyp_55342 q hqW h_step_hyp_45578 m
  have hq : (1 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt
  have h_log_exp_eq_hyp_2 : (((q : ℕ) ^ m : ℕ) : ℝ) = Real.exp (m * Real.log (q : ℕ)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith), Nat.cast_pow]
  set u : ℕ := (q : ℕ) ^ m with hu
  have h_step_hyp_47216 : 2 * |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ K.π / (K.Q : ℝ) ^ 20 := by
    have h1 : |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ Real.exp (-K.val_fld_6270) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), h_log_exp_eq_hyp_2, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-K.val_fld_6270) ≤ K.π / (K.Q : ℝ) ^ 60 := by
      rw [le_div_iff₀ (hN.core_arithmetic_le_lem_4584 60), mul_comm]
      exact hN.normDef_24.2.1
    have h3 := hN.core_arithmetic_le_lem_16 hN.normDef_24.1.le (show 20 < 60 by norm_num)
    have h4 : 0 ≤ K.π / (K.Q : ℝ) ^ 60 := div_nonneg hN.normDef_24.1.le (hN.core_arithmetic_le_lem_4584 60).le
    rw [mul_assoc]
    linarith
  have h_step_hyp_41566 := hc.val_fld_160
  have h_eq_hyp_2670 := h_step_hyp_3674 Z z 0 h_step_hyp_41566 α γ hc.ne (u : ℤ)
  obtain ⟨g, hg⟩ := convex_measure_eq_lem_704 Z (convexMeasureDef_476 Z α γ 1 (u : ℤ)) z 0 _ h_step_hyp_41566 h_eq_hyp_2670
  have zmodZmodDef_144 : MatrixLinearNs2764 (convexMeasureDef_90 g Z) (convexMeasureDef_476 Z α γ 1 (u : ℤ)) (K.π / (K.Q : ℝ) ^ 20) := by
    unfold MatrixLinearNs2764 at hg ⊢
    linarith
  have hπ : K.π / (K.Q : ℝ) ^ 20 ≤ K.π := div_le_self hN.normDef_24.1.le (hN.convex_measure_le_lem_26 20)
  have h_step_hyp_20312 : MatrixLinearNs2764 (convexMeasureDef_90 g Z) (convexMeasureDef_476 Z α γ 1 (u : ℤ)) K.π := by
    unfold MatrixLinearNs2764 at zmodZmodDef_144 ⊢
    linarith
  have happ : matrix_linear_exists_lem_20 (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) Z = convexMeasureDef_476 Z α γ 1 (u : ℤ) := by
    funext β ω
    by_cases hβ : β = α
    · subst hβ
      simp [matrix_linear_exists_lem_20, convexMeasureDef_476, hu]
    · simp [matrix_linear_exists_lem_20, convexMeasureDef_476, hβ]
  refine ⟨g, happ ▸ zmodZmodDef_144, ?_⟩
  have schemes_curves_mem_lem_272 : 1 ≤ K.k := le_trans (by norm_num) hN.nodes.1
  have he1 : 1 ≤ K.coreArithmeticDef_1504 60 := hN.core_arithmetic_le_lem_5704 le_rfl
  have hL := val_fld_5506 K hN σ
  have matrix_linear_le_lem_2438 := val_fld_4764 K hN Z (convexMeasureDef_476 Z α γ 1 (u : ℤ)) z g h_step_hyp_41566 hc.matrix_linear_mem_of_mvpoly_poly_lem_134 hc.card
  have hcc : 1 + 2 ≤ K.Q ^ 59 := le_trans (by norm_num) (hN.prop_fld_278.trans (Nat.le_self_pow (by norm_num) _))
  have hy : K.CoreArithmeticNs3162 Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * K.coreArithmeticDef_1504 60) 100 1 :=
    hL.card_eq_lem_318 Z a y (K.coreArithmeticDef_1504 60) 100 hc.card_eq_lem_318 hc.IsMvpolyPolyCoeffEventuallyPred
  have h_step_hyp_28404 : convexMeasureDef_476 Z α γ 1 ((0 : ℕ) : ℤ) = Z := by
    funext β ω
    by_cases hβ : β = α
    · subst hβ
      simp [convexMeasureDef_476]
    · simp [convexMeasureDef_476, hβ]
  have h0 : K.CoreArithmeticNs3162 Z ((K.k : ℝ≥0) • a) (h 0) (K.k * (2 * K.coreArithmeticDef_1504 60)) 98 2 := by
    have := h_step_hyp_29856 0 (by simpa using (Real.exp_pos K.J).le)
    rwa [h_step_hyp_28404] at this
  have d0 := val_fld_2834 K hN Z _ _ _ _ _ _ 100 98 1 2 matrix_linear_le_lem_2438.2.1 hy h0 (by norm_num) (by norm_num) hcc
  have PolynomialRingsNs498 : dist y ((K.k : ℝ≥0)⁻¹ • h 0) ≤ 4 * K.coreArithmeticDef_1504 60 := by
    refine core_arithmetic_le_lem_3558 schemes_curves_mem_lem_272 he1 ?_
    have := d0.1
    rw [d0.2.2.2.2, sub_zero] at this
    exact (le_abs_self _).trans this
  have hu_le : (u : ℝ) ≤ Real.exp K.J := by
    rw [h_log_exp_eq_hyp_2]
    exact Real.exp_le_exp.2 matrix_eq_zero_lem_168
  have hU := h_step_hyp_29856 u hu_le
  have hgy : K.CoreArithmeticNs3162 (convexMeasureDef_476 Z α γ 1 (u : ℤ)) ((K.k : ℝ≥0) • a) (g • ((K.k : ℝ≥0) • y)) (K.k * K.coreArithmeticDef_1504 60) 99 1 :=
    hL.off _ _ _ _ _ _ _ h_step_hyp_20312 (hL.mv Z _ _ _ _ _ g h_step_hyp_41566.1 hy)
  have d1 := val_fld_2834 K hN (convexMeasureDef_476 Z α γ 1 (u : ℤ)) _ _ _ _ _ _ 99 98 1 2 (matrix_linear_le_lem_2438.2.2 h_step_hyp_20312) hgy hU
    (by norm_num) (by norm_num) hcc
  have hcomm : g • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g • y) := A.convex_measure_eq_lem_4068 g _ y
  have A1 : dist (g • y) ((K.k : ℝ≥0)⁻¹ • h u) ≤ 4 * K.coreArithmeticDef_1504 60 := by
    refine core_arithmetic_le_lem_3558 schemes_curves_mem_lem_272 he1 ?_
    have := d1.1
    rw [d1.2.2.2.2, sub_zero, hcomm] at this
    exact (le_abs_self _).trans this
  have h_eq_hyp_2426 : g • (A.pl q).nu_2 ((m : ℝ≥0) • y) = (A.pl q).nu_2 ((m : ℝ≥0) • (g • y)) := by
    rw [← (A.convex_measure_eq_lem_3856 q g ((m : ℝ≥0) • y) 0 ((A.pl q).nu_2 0)).1]
    exact congrArg _ (A.convex_measure_eq_lem_4068 g _ y)
  have e1 := (core_arithmetic_le_of_prime_lem_60 q m (g • y) ((K.k : ℝ≥0)⁻¹ • h u)).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have matrix_linear_eq_lem_9940 := (core_arithmetic_le_of_prime_lem_60 q m y ((K.k : ℝ≥0)⁻¹ • h 0)).trans
    (mul_le_mul_of_nonneg_left PolynomialRingsNs498 (Nat.cast_nonneg m))
  rw [dist_comm] at matrix_linear_eq_lem_9940 core_arithmetic_exists_lem_630
  have h_lt_hyp_1430 := mul_le_mul_of_nonneg_left (hN.core_arithmetic_le_lem_574 (show 59 < 60 by norm_num)) (Nat.cast_nonneg (α := ℝ) m)
  have h_step_hyp_3144 : 0 ≤ (m : ℝ) * K.coreArithmeticDef_1504 60 := mul_nonneg (Nat.cast_nonneg m) (hN.convex_measure_lt_lem_126 60).le
  rw [h_eq_hyp_2426]
  calc _ ≤ _ := dist_triangle4 _ ((A.pl q).nu_2 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h u))
        ((A.pl q).nu_2 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h 0)) _
    _ ≤ m * (4 * K.coreArithmeticDef_1504 60) + m * K.coreArithmeticDef_1504 60 + m * (4 * K.coreArithmeticDef_1504 60) := add_le_add (add_le_add e1 core_arithmetic_exists_lem_630) matrix_linear_eq_lem_9940
    _ ≤ m * K.coreArithmeticDef_1504 59 := by linarith

end Arithmetic2.E.CoreArithmeticNs3364
