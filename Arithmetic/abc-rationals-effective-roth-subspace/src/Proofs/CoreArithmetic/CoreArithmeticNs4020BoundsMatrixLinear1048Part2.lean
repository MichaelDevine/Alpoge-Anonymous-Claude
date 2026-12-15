import Proofs.CoreArithmetic.CoreArithmeticNs4020DefsMatrixLinearNs1420
import Proofs.CombinatoricsGraph.ConvexMeasureNs72CardAbsLe

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370
open Arithmetic2.ConvexMeasureBoxNs (ConvexMeasureSitesNs coeff_abs_eq_zero_lem IsConvexMeasureLePred)

private theorem matrix_linear_prop_lem_1048 {s : Sc} {p : ℕ} {η : ℝ} (h0 : 0 < η) (h4 : η < 1 / 4) (hl : 2 ≤ s.lam)
    (matrix_eq_zero_lem_168 : 768 * s.lam ^ 2 ≤ s.J) (hp : s.J ^ 10 ≤ p) : ConvexMeasureNs1122 p η s.lam := by
  have hJ1 : 1 ≤ s.J := by nlinarith
  have h_le_hyp_14680 : s.J ≤ p := (le_self_pow₀ hJ1 (by norm_num)).trans hp
  refine ⟨?_, h0, h4, hl, by nlinarith⟩
  exact_mod_cast (show (7 : ℝ) ≤ p by nlinarith)

private theorem core_arithmetic_le_lem_4200 {s : Sc} (hl : 2 ≤ s.lam) (matrix_eq_zero_lem_168 : 768 * s.lam ^ 2 ≤ s.J) :
    16 * (s.idealNormIdealDiscrDef_2 : ℝ) * √(Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J) ≤ 1 := by
  have h_lt_hyp_1466 : 0 < s.J := by nlinarith
  have hx0 : 0 ≤ s.J⁻¹ := inv_nonneg.2 h_lt_hyp_1466.le
  have hx : 2 * s.J⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one h_lt_hyp_1466]; nlinarith
  have hH := ConvexMeasureNs72.log_le_lem_1468 (q := 2 * s.J⁻¹ ^ 3) (by positivity) (by nlinarith [pow_two_nonneg s.J⁻¹])
  have hsq : √(2 * s.J⁻¹ ^ 3) ≤ s.J⁻¹ := Real.sqrt_le_iff.2 ⟨hx0, by nlinarith [pow_two_nonneg s.J⁻¹]⟩
  have hxJ : s.J⁻¹ * s.J = 1 := inv_mul_cancel₀ h_lt_hyp_1466.ne'
  have hy : Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J ≤ 3 * s.J⁻¹ := by
    have : 2 * s.J⁻¹ ^ 3 * s.J = 2 * s.J⁻¹ ^ 2 := by rw [pow_succ, mul_assoc, mul_assoc, hxJ, mul_one]
    nlinarith
  have hy0 : 0 ≤ Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J :=
    add_nonneg (Real.binEntropy_nonneg (by positivity) (by nlinarith [pow_two_nonneg s.J⁻¹])) (by positivity)
  have h_le_hyp_4776 : 768 * s.lam ^ 2 * s.J⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one h_lt_hyp_1466]; exact matrix_eq_zero_lem_168
  rw [Sc.idealNormIdealDiscrDef_2, Real.coe_toNNReal _ (by linarith)]
  refine (pow_le_one_iff_of_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hy0]
  nlinarith

section Bounds
variable [K : ConvexMeasureSitesNs] {n a : ℕ} {s : Sc}

private theorem witt_subspace_le_lem_508 [hn : ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] (h : MatrixLinearNs106 n a s) :
    11 * (n : ℝ) + 4 ≤ coeff_abs_eq_zero_lem s ∧ coeff_abs_eq_zero_lem s ^ 2 ≤ s.lam ∧ 768 * s.lam ^ 2 ≤ s.J ∧
      (2 * s.J ^ 10) ^ (n + 3) * s.J ^ 20 ≤ s.ArtinGaloisStruct12 n 10 := by
  have ev {q : Sc → Prop} (hq : ∀ᶠ s' in ConvexMeasureBoxNs.val_eq_lem_8, q s') : q s := ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 hq s h.ok
  refine ⟨ev (ConvexMeasureBoxNs.convex_measure_eventually_lem_10 _ (ConvexMeasureBoxNs.convex_measure_le_lem_2968 (by linarith [hn.le, K.m.cast_nonneg (α := ℝ)]))), ?_,
    ev (ConvexMeasureBoxNs.convex_measure_le_lem_3066 768 2 (ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))),
    (ev (ConvexMeasureBoxNs.convex_measure_le_lem_2348 n (C₀ := 10) (by norm_num))).2.2⟩
  simpa using ev (ConvexMeasureBoxNs.convex_measure_le_lem_3816 1 2 (ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)))

private theorem core_arithmetic_lt_lem_532 (h : MatrixLinearNs106 n a s) (ht : 4 ≤ coeff_abs_eq_zero_lem s) :
    0 < coreArithmeticDef_1002 n a s ∧ coreArithmeticDef_1002 n a s < 1 / 4 := by
  have core_arithmetic_eq_lem_1284 : 1 ≤ coeff_abs_eq_zero_lem s := by linarith
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have deriv_coeff_nat_deg_le_lem_6 : coeff_abs_eq_zero_lem s ^ 2 ≤ coeff_abs_eq_zero_lem s ^ (2 * a) := pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by linarith [h.accuracy])
  have h_eq_hyp_4822 : (card_le_lem_296 n a s : ℝ) = 8 * n * coeff_abs_eq_zero_lem s ^ (2 * a) := Real.coe_toNNReal _ (by positivity)
  have polynomial_rings_eq_lem_2624 : 16 ≤ coeff_abs_eq_zero_lem s ^ 2 := by nlinarith
  have hA : 8 * coeff_abs_eq_zero_lem s ^ 2 ≤ (card_le_lem_296 n a s : ℝ) := by rw [h_eq_hyp_4822]; nlinarith
  have hq : 2 / (card_le_lem_296 n a s : ℝ) ≤ 1 / 64 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have he : IsConvexMeasureLePred s = (coeff_abs_eq_zero_lem s ^ 2)⁻¹ := by rw [ConvexMeasureBoxNs.IsConvexMeasureLePred, inv_pow]
  have matrix_linear_eq_zero_lem_1192 : IsConvexMeasureLePred s ≤ 1 / 16 := by rw [he]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  refine ⟨add_pos (by rw [he]; positivity) (div_pos two_pos (by linarith)), ?_⟩
  rw [coreArithmeticDef_1002]; linarith

end Bounds

theorem core_arithmetic_eq_lem_4926 : IsCoreArithmeticLePred426 := by
  intro _ n a s _ _ h p
  obtain ⟨ht, core_arithmetic_prop_lem_1342, matrix_eq_zero_lem_168, hbase⟩ := witt_subspace_le_lem_508 h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have matrix_linear_prop_lem_1010 : 4 ≤ coeff_abs_eq_zero_lem s := by linarith
  have hl : 2 ≤ s.lam := by nlinarith
  have hJ1 : 1 ≤ s.J := by nlinarith
  obtain ⟨hp1, hp2⟩ : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) ∧ ((p.1 : ℕ) : ℝ) ≤ 2 * s.J ^ 10 := p.2
  obtain ⟨hu0, h_lt_hyp_562⟩ := core_arithmetic_lt_lem_532 h matrix_linear_prop_lem_1010
  have he : IsConvexMeasureLePred s = (coeff_abs_eq_zero_lem s ^ 2)⁻¹ := by rw [ConvexMeasureBoxNs.IsConvexMeasureLePred, inv_pow]
  have he0 : 0 < IsConvexMeasureLePred s := by rw [he]; positivity
  have h_lt_hyp_2108 : IsConvexMeasureLePred s < 1 / 4 := by rw [he]; exact inv_lt_of_inv_lt₀ (by norm_num) (by nlinarith)
  have hP := matrix_linear_prop_lem_1048 hu0 h_lt_hyp_562 hl matrix_eq_zero_lem_168 hp1
  have h_log_ne_zero_hyp : (s.idealNormIdealDiscrDef_2 : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hθ : (convexMeasureDef_858 (coreArithmeticDef_1002 n a s) s.lam : ℝ) = s.lam * (2 - coreArithmeticDef_1002 n a s / 2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  have hR : (convexMeasureDef_912 (coreArithmeticDef_1002 n a s) s.lam : ℝ) = s.lam * (1 + coreArithmeticDef_1002 n a s / 2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  rw [h_log_ne_zero_hyp]
  refine ⟨⟨hP.val_fld_5902, ?_, ?_, ⟨?_, matrix_linear_prop_lem_1010, ?_⟩, core_arithmetic_le_lem_4200 hl matrix_eq_zero_lem_168⟩, matrix_linear_prop_lem_1048 he0 h_lt_hyp_2108 hl matrix_eq_zero_lem_168 hp1, hP, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_add, NNReal.coe_mul, hθ, hR, h_log_ne_zero_hyp]
    push_cast; ring
  · rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    rw [hθ, hR, h_log_ne_zero_hyp]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · have hp0 : 0 < ((p.1 : ℕ) : ℝ) := by nlinarith [one_le_pow₀ (n := 10) hJ1]
    have diff_on_diff_exists_lem_8 : Real.log ((p.1 : ℕ) : ℝ) ≤ 1 + 10 * coeff_abs_eq_zero_lem s :=
      calc Real.log ((p.1 : ℕ) : ℝ) ≤ Real.log (2 * s.J ^ 10) := Real.log_le_log hp0 hp2
        _ = Real.log 2 + 10 * Real.log s.J := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
        _ ≤ 1 + 10 * coeff_abs_eq_zero_lem s := by linarith [Real.log_two_lt_d9, h.ok.2.2.2]
    calc (n : ℝ) * Real.log ((p.1 : ℕ) : ℝ) ≤ n * (1 + 10 * coeff_abs_eq_zero_lem s) := by gcongr
      _ ≤ coeff_abs_eq_zero_lem s ^ 2 := by nlinarith
  · nlinarith
  · have h_le_hyp_10318 : 1 ≤ 2 * s.J ^ 10 := by nlinarith [one_le_pow₀ (n := 10) hJ1]
    rw [Sc.matrix_linear_le_lem_4, pow_one]
    push_cast
    calc ((p.1 : ℕ) : ℝ) ^ n ≤ (2 * s.J    ^ 10) ^ n := pow_le_pow_left₀ (by positivity) hp2 n
      _ ≤ (2 * s.J ^ 10) ^ (n + 3) * s.J   ^ 20 :=
        (pow_le_pow_right₀ h_le_hyp_10318 (by omega)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hJ1))
      _ ≤ s.ArtinGaloisStruct12 n 10 := hbase
      _ ≤ (s.ArtinGaloisStruct12 n 10 : ℝ) + 2 := by linarith

end Arithmetic2.E.CoreArithmeticNs4020
