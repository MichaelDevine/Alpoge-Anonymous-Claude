import Proofs.CoreArithmetic.CoreArithmeticNs4020DefsMatrixLinearNs1420Part2
import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290Part2

section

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
  have hH := ConvexMeasureNs72.log_le_lem_1468 (q := 2 * s.J⁻¹ ^ 3) (by positivity)
      (by nlinarith [pow_two_nonneg s.J⁻¹])
  have hsq : √(2 * s.J⁻¹ ^ 3) ≤ s.J⁻¹ :=
      Real.sqrt_le_iff.2 ⟨hx0, by nlinarith [pow_two_nonneg s.J⁻¹]⟩
  have hxJ : s.J⁻¹ * s.J = 1 := inv_mul_cancel₀ h_lt_hyp_1466.ne'
  have hy : Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J ≤ 3 * s.J⁻¹ := by
    have : 2 * s.J⁻¹ ^ 3 * s.J = 2 * s.J⁻¹ ^ 2 := by
      rw [pow_succ, mul_assoc, mul_assoc, hxJ, mul_one]
    nlinarith
  have hy0 : 0 ≤ Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J :=
    add_nonneg (Real.binEntropy_nonneg (by positivity) (by nlinarith [pow_two_nonneg s.J⁻¹]))
        (by positivity)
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
  have ev {q : Sc → Prop} (hq : ∀ᶠ s' in ConvexMeasureBoxNs.val_eq_lem_8, q s') : q s :=
      ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 hq s h.ok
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
        (pow_le_pow_right₀ h_le_hyp_10318 (by omega)).trans
            (le_mul_of_one_le_right (by    positivity) (one_le_pow₀ hJ1))
      _ ≤ s.ArtinGaloisStruct12 n 10 := hbase
      _ ≤ (s.ArtinGaloisStruct12 n 10 : ℝ) + 2 := by linarith

end Arithmetic2.E.CoreArithmeticNs4020

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370
open Arithmetic2.ConvexMeasureBoxNs (ConvexMeasureSitesNs coeff_abs_eq_zero_lem IsConvexMeasureLePred coreArithmeticDef_1504)

private theorem core_arithmetic_le_lem_3346 {η η' : ℝ} (h0 : 0 ≤ η) (hle : η ≤ η') (h1 : η' ≤ 1) :
    absDef_16 η' - absDef_16 η ≤ η' - η := by
  have hA : 0 < 1 + η / 2 := by linarith
  have hB : 0 < 1 - η / 4 := by linarith
  have hA' : 0 < 1 + η' / 2 := by linarith
  have hB' : 0 < 1 - η' / 4 := by linarith
  unfold absDef_16
  rw [← Real.log_div (div_pos hA' hB').ne' (div_pos hA hB).ne']
  refine (Real.log_le_sub_one_of_pos (div_pos (div_pos hA' hB') (div_pos hA hB))).trans ?_
  rw [div_div_div_eq, sub_le_iff_le_add, div_le_iff₀ (mul_pos hB' hA)]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hle) h0) (by linarith : (0 : ℝ) ≤ 4 - η'),
    mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 h1)]

private theorem core_arithmetic_le_lem_3084 {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : absDef_16 η ≤ η := by
  have h := core_arithmetic_le_lem_3346 le_rfl h0 h1
  simpa [absDef_16] using h

section Bounds
variable [K : ConvexMeasureSitesNs] {n a : ℕ} {s : Sc}

private theorem core_arithmetic_le_lem_5486 [hn : ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] (h : MatrixLinearNs106 n a s) : 10 ^ 6 * ((n : ℝ) + 1) ^ 3 ≤
    coeff_abs_eq_zero_lem s := by
  refine le_trans ?_ h.ok.1
  have := hn.le
  unfold ConvexMeasureSitesNs.T
  gcongr

private theorem core_arithmetic_le_lem_5716 [ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] (h : MatrixLinearNs106 n a s) : 10 ^ 6 * ((n : ℝ) + 1) ≤
    coeff_abs_eq_zero_lem s := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 3 := le_self_pow₀ h1 (by norm_num)
  linarith [core_arithmetic_le_lem_5486 h]

private theorem core_arithmetic_le_lem_5124 [ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] (h : MatrixLinearNs106 n a s) : coeff_abs_eq_zero_lem s ≤ s.J := by
  have ht : 1 ≤ coeff_abs_eq_zero_lem s := by linarith [core_arithmetic_le_lem_5716 h, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have matrix_linear_ne_zero_lem_686 : K.al ≠ 0 := by have := h.exponent; omega
  have hl : coeff_abs_eq_zero_lem s ≤ s.lam := (le_self_pow₀ ht matrix_linear_ne_zero_lem_686).trans h.ok.2.1
  have hbe : K.be ≠ 0 := by have := K.prop_fld_234; omega
  exact hl.trans ((le_self_pow₀ (ht.trans hl) hbe).trans h.ok.2.2.1)

private theorem core_arithmetic_le_lem_1962 (h : 0 ≤ coeff_abs_eq_zero_lem s) : (card_le_lem_296 n a s : ℝ) = 8 * n * coeff_abs_eq_zero_lem s ^ (2 * a) :=
  Real.coe_toNNReal _ (by positivity)

omit K in
private theorem core_arithmetic_le_lem_126 (matrix_eq_zero_lem_168 : 6 ≤ s.J) (k : ℕ) : 2 * (s.matrix_linear_le_lem_4 n 10 k : ℝ) * s.J ^ 45 ≤
    s.matrix_linear_le_lem_4 n 10 (k + 1) := by
  simp only [Sc.matrix_linear_le_lem_4]
  push_cast
  have hJ1 : 1 ≤ s.J := by linarith
  have hB : s.J ^ 60 ≤ (s.ArtinGaloisStruct12 n 10 : ℝ) := by
    refine (pow_le_pow_right₀ hJ1 (show 60 ≤ (n + 4) * 10 + 20 by omega)).trans ?_
    simp only [Sc.ArtinGaloisStruct12]
    exact Nat.le_ceil _
  have hX : 1 ≤ (s.ArtinGaloisStruct12 n 10 : ℝ) ^ k := one_le_pow₀ ((one_le_pow₀ hJ1).trans hB)
  have hY : 0 ≤ s.J ^ 45 := by positivity
  have h_le_hyp_6742 : 6 ≤ s.J ^ 15 := matrix_eq_zero_lem_168.trans (le_self_pow₀ hJ1 (by norm_num))
  have h1 : 6 * ((s.ArtinGaloisStruct12 n 10 : ℝ) ^ k * s.J ^ 45) ≤ (s.ArtinGaloisStruct12 n 10 : ℝ) ^ k * s.ArtinGaloisStruct12 n 10 := by
    have : s.J ^ 60 = s.J ^ 45 * s.J ^ 15 := by rw [← pow_add]
    nlinarith [mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ (s.ArtinGaloisStruct12 n 10 : ℝ) ^ k),
      mul_le_mul_of_nonneg_left h_le_hyp_6742 (mul_nonneg (by linarith : (0 : ℝ) ≤ (s.ArtinGaloisStruct12 n 10 : ℝ) ^ k) hY)]
  have h2 : s.J ^ 45 ≤ (s.ArtinGaloisStruct12 n 10 : ℝ) ^ k * s.J ^ 45 := by nlinarith
  calc 2 * ((s.ArtinGaloisStruct12 n 10 : ℝ) ^ k + 2) * s.J ^ 45 =
        2 * ((s.ArtinGaloisStruct12 n 10 : ℝ) ^ k * s.J ^ 45) + 4 * s.J ^ 45 := by ring
    _ ≤ (s.ArtinGaloisStruct12 n 10 : ℝ) ^ k * s.ArtinGaloisStruct12 n 10 := by linarith
    _ ≤ (s.ArtinGaloisStruct12 n 10 : ℝ) ^ (k + 1) + 2 := by rw [pow_succ]; linarith

omit K in
private theorem matrix_linear_le_lem_2 (matrix_eq_zero_lem_168 : 3 ≤ s.J) :
    (size n s 0 : ℝ) ≤ s.J ^ ((10 * n + 61) * (3 * n + 51) + 1) := by
  have hJ1 : 1 ≤ s.J := by linarith
  simp only [size, Sc.matrix_linear_le_lem_4, Nat.sub_zero]
  push_cast
  have hb : (s.ArtinGaloisStruct12 n 10 : ℝ) ≤ s.J ^ (10 * n + 61) := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ s.J ^ ((n + 4) * 10 + 20))
    have h2 : (1 : ℝ) ≤ s.J ^ ((n + 4) * 10 + 20) := one_le_pow₀ hJ1
    have h3 : s.J ^ (10 * n + 61) = s.J ^ ((n + 4) * 10 + 20) * s.J := by
      rw [← pow_succ]; ring_nf
    simp only [Sc.ArtinGaloisStruct12] at *
    nlinarith
  have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ s.ArtinGaloisStruct12 n 10 := Nat.cast_nonneg _
  have hp : (s.ArtinGaloisStruct12 n 10 : ℝ) ^ (3 * n + 51) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) :=
      pow_le_pow_left₀ polynomial_rings_eq_lem_496 hb _
  have hq : (1 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) := one_le_pow₀ (one_le_pow₀ hJ1)
  rw [pow_succ s.J, pow_mul]
  nlinarith [mul_le_mul_of_nonneg_left matrix_eq_zero_lem_168
      (by linarith : (0 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51))]

end Bounds

theorem core_arithmetic_le_lem_2204 : IsLogLePred70 := by
  intro K n a s hn _ h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have core_arithmetic_prop_lem_1342 := core_arithmetic_le_lem_5716 h
  have core_arithmetic_eq_lem_1284 : 1 ≤ coeff_abs_eq_zero_lem s := by linarith
  have matrix_linear_exists_lem_1318 : 0 < coeff_abs_eq_zero_lem s := by linarith
  have matrix_eq_zero_lem_168 := core_arithmetic_le_lem_5124 h
  have h_eq_hyp_4822 := core_arithmetic_le_lem_1962 (n := n) (a := a) (s := s) matrix_linear_exists_lem_1318.le
  have hpa : 1 ≤ coeff_abs_eq_zero_lem s ^ (2 * a) := one_le_pow₀ core_arithmetic_eq_lem_1284
  have polynomial_rings_eq_lem_2624 : coeff_abs_eq_zero_lem s ≤ coeff_abs_eq_zero_lem s ^ 2 := le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num)
  have h_le_hyp_11142 : 0 ≤ IsConvexMeasureLePred s := by unfold Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred; positivity
  have hinv : (coeff_abs_eq_zero_lem s)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ matrix_linear_exists_lem_1318 (by norm_num)]; linarith
  have h_le_hyp_15252 : IsConvexMeasureLePred s ≤ 1 / 4 := by
    unfold Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred
    calc (coeff_abs_eq_zero_lem s)⁻¹ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 matrix_linear_exists_lem_1318.le) hinv 2
      _ = 1 / 4 := by norm_num
  have mvpoly_poly_ideal_exists_lem_42 : n * (coreArithmeticDef_1002 n a s - IsConvexMeasureLePred s) = coreArithmeticDef_1504 s a ^ 2 / 4 := by
    rw [coreArithmeticDef_1002, h_eq_hyp_4822]; unfold Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504; simp only [inv_pow]; field_simp; ring
  have hga : 0 ≤ coreArithmeticDef_1002 n a s - IsConvexMeasureLePred s := by
    rw [coreArithmeticDef_1002, h_eq_hyp_4822]; simp only [add_sub_cancel_left]; positivity
  have matrix_linear_eq_lem_4016 : coreArithmeticDef_1504 s a ^ 2 ≤ 1 := by
    unfold Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504
    exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) (by linarith))
  have h_det_eq_hyp_6 : coreArithmeticDef_1002 n a s - IsConvexMeasureLePred s ≤ 1 / 4 := by
    have : n * (coreArithmeticDef_1002 n a s - IsConvexMeasureLePred s) ≤ 1 / 4 := by rw [mvpoly_poly_ideal_exists_lem_42]; linarith
    nlinarith
  have core_arithmetic_le_lem_1142 : (n : ℝ) * IsConvexMeasureLePred s ≤ 1 / 2 := by
    unfold Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  have hP : (4 * a + 4) * (n + 1) + 1 = 2 * ((2 * a + 2) * (n + 1)) + 1 := by ring
  have h_step_hyp_43844 : coeff_abs_eq_zero_lem s * expDef_4 n a s = ((coeff_abs_eq_zero_lem s)⁻¹ ^ ((2 * a + 2) * (n + 1))) ^ 2 := by
    rw [expDef_4]; unfold Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504; rw [hP]; simp only [inv_pow]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k => core_arithmetic_le_lem_126 (by linarith) k, ?_⟩
  · rw [← NNReal.coe_le_coe, NNReal.coe_one, h_eq_hyp_4822]; nlinarith
  · rw [h_eq_hyp_4822, wittSubspaceDef_534, pow_add]
    nlinarith [mul_le_mul_of_nonneg_right (show 1616 * (n : ℝ) ≤ coeff_abs_eq_zero_lem s ^ 2 by linarith)
      (show (0 : ℝ) ≤ coeff_abs_eq_zero_lem s ^ (2 * a) by positivity)]
  · have hl : coeff_abs_eq_zero_lem s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam :=
      (pow_le_pow_right₀ core_arithmetic_eq_lem_1284 h.exponent).trans h.ok.2.1
    have he : coeff_abs_eq_zero_lem s ^ 6 = expDef_4 n a s ^ 3 * coeff_abs_eq_zero_lem s ^ ((12 * a + 12) * (n + 1) + 9) := by
      rw [expDef_4]; unfold Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504; simp only [inv_pow]; field_simp; ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hl (by rw [expDef_4]; unfold Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504; positivity)
  · rw [h_step_hyp_43844, Real.sqrt_sq (by positivity), wittSubspaceDef_534, ← pow_mul, ← mul_pow, mul_inv_cancel₀ matrix_linear_exists_lem_1318.ne',
        one_pow]
  · rw [← mvpoly_poly_ideal_exists_lem_42]
    exact mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_3346 h_le_hyp_11142 (by linarith) (by linarith)) (by linarith)
  · have h1 := core_arithmetic_le_lem_3084 (η := coreArithmeticDef_1002 n a s) (by linarith) (by linarith)
    nlinarith
  · have hs := matrix_linear_le_lem_2 (n := n) (s := s) (by linarith)
    have hpos : (0 : ℝ) < size n s 0 := by
      have := Sc.convex_measure_le_lem_1610 s n 10 (3 * n + 51 - 0); simp only [size]; positivity
    have diff_on_diff_exists_lem_8 := (Real.log_le_log hpos hs).trans_eq (Real.log_pow _ _)
    have hM : (((10 * n + 61) * (3 * n + 51) + 1 : ℕ) : ℝ) * Real.log s.J ≤
        (((10 * n + 61) * (3 * n + 51) + 1 : ℕ) : ℝ) * coeff_abs_eq_zero_lem s :=
      mul_le_mul_of_nonneg_left h.ok.2.2.2 (Nat.cast_nonneg _)
    push_cast at hM diff_on_diff_exists_lem_8
    have matrix_linear_eq_of_mvpoly_poly_lem_444 : 400 * (n : ℝ) * ((10 * n + 61) * (3 * n + 51) + 1) ≤ coeff_abs_eq_zero_lem s := by
      have := core_arithmetic_le_lem_5486 h
      nlinarith [mul_nonneg (mul_nonneg (n.cast_nonneg : (0 : ℝ) ≤ n) n.cast_nonneg) n.cast_nonneg,
        mul_nonneg (n.cast_nonneg : (0 : ℝ) ≤ n) n.cast_nonneg]
    calc 400 * (n : ℝ) * Real.log (size n s 0 : ℝ)
        ≤ 400 * n * (((10 * n + 61) * (3 * n + 51) + 1) * coeff_abs_eq_zero_lem s) := by
          gcongr; linarith
      _ = 400 * n * ((10 * n + 61) * (3 * n + 51) + 1) * coeff_abs_eq_zero_lem s := by ring
      _ ≤ coeff_abs_eq_zero_lem s * coeff_abs_eq_zero_lem s := by gcongr
      _ = coeff_abs_eq_zero_lem s ^ 2 := by ring

end Arithmetic2.E.CoreArithmeticNs4020

end

end

noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

theorem core_arithmetic_eq_lem_5528 : CoreArithmeticStruct290 := by
  intro Γ Δ Θ T Z E h hE
  obtain ⟨I, hI⟩ := (h.1.mvpoly_poly_eq_lem_28 h.2.1).mvpoly_poly_eq_lem_28 hE
  have deriv_coeff_nat_deg_le_lem_2 : DependsOn T (I : Set CombinatoricsGraphNs16) := fun _ _ e => congrArg (fun x => x.1.1) (hI e)
  have derivDef_74 : DependsOn Z (I : Set CombinatoricsGraphNs16) := fun _ _ e => congrArg (fun x => x.1.2) (hI e)
  have h_step_hyp_4704 : DependsOn (mvpoly_poly_eq_lem_28 E T) (I : Set CombinatoricsGraphNs16) := fun _ _ e =>
    Prod.ext (congrArg Prod.snd (hI e)) (congrArg (fun x => x.1.1) (hI e))
  obtain ⟨σ, I', core_arithmetic_eq_lem_5888, hσ⟩ := disjoint_exists_lem_6 I ∅
  have h_step_hyp_35600 : DependsOn (convex_measure_eq_lem_1760 σ Z) (I' : Set CombinatoricsGraphNs16) := by
    simpa using hσ.combinatorics_graph_prop_of_disjoint_lem (Finset.disjoint_empty_left _) (Z := Z) (by simpa using derivDef_74)
  have lin_indep_submodule_disjoint_exists_lem : Disjoint I I' := (core_arithmetic_eq_lem_5888.mono_right Finset.subset_union_left).symm
  have law : ConvexMeasureNs752 (mvpoly_poly_eq_lem_28 T (convex_measure_eq_lem_1760 σ Z)) (mvpoly_poly_eq_lem_28 T Z) :=
    CombinatoricsGraphNs104.convex_measure_prop_lem_172 (convex_measure_prop_of_disjoint_lem_2 deriv_coeff_nat_deg_le_lem_2 h_step_hyp_35600 lin_indep_submodule_disjoint_exists_lem) h (fun _ => rfl)
      (CombinatoricsGraphNs104.convex_measure_eq_lem_6550 h.2.1 σ)
  obtain ⟨g, hg⟩ := conj' (h.1.mvpoly_poly_eq_lem_28 (h.2.1.convex_measure_eq_lem_1760 σ)) (h.1.mvpoly_poly_eq_lem_28 h.2.1) law
  have hT : convex_measure_eq_lem_1760 g T = T := congrArg (fun W ω => (W ω).1) hg
  have IsConvexMeasureExistsPred82 : convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 σ Z) = Z := congrArg (fun W ω => (W ω).2) hg
  refine ⟨g, hT, ?_⟩
  have key := (convex_measure_prop_of_disjoint_lem_2 h_step_hyp_4704 h_step_hyp_35600 lin_indep_submodule_disjoint_exists_lem).convex_measure_eq_lem_1760 g
  rwa [show convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 E T) = mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g E) (convex_measure_eq_lem_1760 g T) from rfl, hT, IsConvexMeasureExistsPred82] at key

end Arithmetic2.E.CoreArithmeticNs4020

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176

namespace CoreArithmeticNs2856

variable {p : ℕ} [Fact p.Prime] [NeZero p] {CoreArithmeticNs632 : primeZmodDef_40 p} {n : ℕ} {lam η : ℝ}

theorem abs_le_lem_648 (S : ConvexMeasureIncNs CoreArithmeticNs632 n lam η) (r : CoreArithmeticNs632.M.F) {e : ℝ} {y : S.W.M.F}
    (hy : dist r (S.convexMeasureDef_4 y) ≤ e) : ConvexMeasureNs650 {v : S.W.M.F | dist r (S.convexMeasureDef_4 v) ≤ e} := by
  have iso : Isometry S.convexMeasureDef_4 := ConvexMeasureNs826.convex_measure_eq_lem_3730 S.φ S.matrixLinearDef_900
  refine ⟨isClosed_le (continuous_const.dist iso.continuous) continuous_const, ?_, y, hy⟩
  intro a ha b hb t ht
  simp only [Set.mem_ofPred_eq] at ha hb ⊢
  rw [convex_measure_eq_lem_2566 iso a b ht]
  have cn := convex_measure_le_lem_3406 (S.convexMeasureDef_4 a) (S.convexMeasureDef_4 b) r ht
  have e0 : 0 ≤ e := dist_nonneg.trans ha
  have sq : dist r (polynomial_rings_eq_lem_2166 (S.convexMeasureDef_4 a) (S.convexMeasureDef_4 b) t) ^ 2 ≤ e ^ 2 := by
    have polynomialRingsDef_692 := pow_le_pow_left₀ dist_nonneg ha 2
    have artin_galois_le_lem_2234 := pow_le_pow_left₀ dist_nonneg hb 2
    have cross : 0 ≤ t * (1 - t) * dist (S.convexMeasureDef_4 a) (S.convexMeasureDef_4 b) ^ 2 :=
      mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
    nlinarith [ht.1, ht.2]
  exact (pow_le_pow_iff_left₀ dist_nonneg e0 two_ne_zero).1 sq

end CoreArithmeticNs2856

theorem core_arithmetic_eq_lem_9854 : CoreArithmeticNs2856 := by
  intro p _ _ CoreArithmeticNs632 n lam η e Γ Δ S Z T y r IsConvexMeasureExistsPred82 hT hy h
  obtain ⟨I, hI⟩ := IsConvexMeasureExistsPred82
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := hT
  have one : dist r (S.convexMeasureDef_4 y) ≤ e := by simpa using h 1 rfl
  exact CoreArithmeticNs3634.core_arithmetic_mem_of_disjoint_lem (I₀ := ∅) (Finset.disjoint_empty_right (I ∪ J))
    (hI.mono (by simp)) ((hy.convex_measure_prop_lem_1182 matrix_eq_zero_lem_168).mono Finset.subset_union_right)
    (CoreArithmeticNs2856.abs_le_lem_648 S r one) fun g _ hg _ _ => h g hg

end Arithmetic2.E.CoreArithmeticNs4020

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs3634 CoreArithmeticNs3666

private theorem convex_measure_eq_lem_196 {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {Γ Δ : Type}
    [Fintype Γ]
    {x y : (towerBound → Γ) → W.M.F} (hx : Eqv x) (hy : ConvexMeasureStruct116 y) {A D : towerBound → Γ} {Z : towerBound → Δ}
    {z : W.M.F} (hz : ConvexMeasureConeNs2 Z z) (t : WittSubspaceNs64 A D Z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = (y D ⊞₂ z) ⊞₂ x A := by
  have fx := (hx.polynomial_rings_exists_lem t.val_fld_2576).mono (convex_measure_eq_lem_7102 A Z)
  have abelianHeightsDef_16 := hz.mono (inj_eq_lem_156 A Z)
  have n := hy.coreArithmeticDef_824 D t.val_fld_6418
  have polynomial_rings_eq_lem_7266 := hy.eqv.polynomial_rings_exists_lem t.val_fld_6418
  exact ⟨by rw [(convex_measure_eq_lem_3186 t.core_arithmetic_eq_lem_16774 n polynomial_rings_eq_lem_7266 fx abelianHeightsDef_16).2, convex_measure_eq_lem_5090 (y D)],
    by rw [convex_measure_eq_lem_5090 (x A), (convex_measure_eq_lem_3186 t.core_arithmetic_eq_lem_16774 n polynomial_rings_eq_lem_7266 abelianHeightsDef_16 fx).2]⟩

private theorem core_arithmetic_le_of_prime_lem_82 {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {Γ Δ : Type}
    [Fintype Γ]
    [AddCommGroup Γ] {x y : (towerBound → Γ) → W.M.F} (hx : Eqv x) (hy : ConvexMeasureStruct116 y) {A D : towerBound → Γ} {Z : towerBound → Δ}
    {z : W.M.F} {a : ℝ} (hz : ConvexMeasureConeNs2 Z z) (h : IsConvexMeasureLePred118 a x y) (t : WittSubspaceNs64 A D Z) :
    dist (y D ⊞₂ (x (fun ω => A ω + D ω) ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ a := by
  rw [(convex_measure_eq_lem_196 hx hy hz (t.left Prod.fst)).1, (convex_measure_eq_lem_196 hx hy hz t).1]
  exact (convex_measure_le_lem_2110 _ _ _).trans (h _ _ t.deriv_norm_eventually_lem)

private theorem core_arithmetic_le_of_prime_lem {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense]
    {Γ Δ : Type} [Fintype Γ]
    [AddCommGroup Γ] {x y : (towerBound → Γ) → W.M.F} (hx : Eqv x) (hy : ConvexMeasureStruct116 y) {A D : towerBound → Γ} {Z : towerBound → Δ}
    {f : Δ → Γ} {z : W.M.F} {b : ℝ} (hz : ConvexMeasureConeNs2 Z z) (h : ConvexMeasureNs250 b y Z f z) (t : WittSubspaceNs64 A D Z) :
    dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x A ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ b := by
  rw [(convex_measure_eq_lem_196 hx hy hz (t.right f)).2, (convex_measure_eq_lem_196 hx hy hz t).2]
  exact (convex_measure_le_lem_2110 _ _ _).trans (h _ t.val_fld_6418 t.matrix_linear_eq_zero_of_sum_prod_lem)

theorem core_arithmetic_eq_lem_17344 : IsPrimeEqPred96 := by
  intro p _ _ W _ Γ Δ _ _ x y Z f z a b hx hy hz h h' E hE hi
  obtain ⟨D, t⟩ := mvpoly_poly_eq_zero_lem_158 hE hi
  have IsMvpolyPolyEqPred34 : (fun ω => E ω + f (Z ω) + D ω) = fun ω => E ω + (D ω + f (Z ω)) :=
      funext fun _ => by abel
  have f₁ : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E Z) (x fun ω => E ω + f (Z ω)) :=
    (hx.polynomial_rings_exists_lem (shift hE hi f).1).mono (convex_measure_exists_lem_434 (fun q : Γ × Δ => q.1 + f q.2) (mvpoly_poly_eq_lem_28 E Z))
  have abelianHeightsDef_16 := hz.mono (inj_eq_lem_156 E Z)
  rw [← (convex_measure_eq_lem_3186 t.core_arithmetic_eq_lem_16774 (hy.coreArithmeticDef_824 D t.val_fld_6418) (hy.eqv.polynomial_rings_exists_lem t.val_fld_6418) ((closed_abs_eq_lem_2 _).1.box _ f₁ _ abelianHeightsDef_16)
    ((closed_abs_eq_lem_2 _).1.box _ ((hx.polynomial_rings_exists_lem hE).mono (convex_measure_eq_lem_7102 E Z)) _ abelianHeightsDef_16)).1]
  have s₁ : dist (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z))
      (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z)) ≤ a :=
    core_arithmetic_le_of_prime_lem_82 hx hy hz h (t.left fun q => f q.2)
  have s₂ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z))
      (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z)) ≤ b :=
    core_arithmetic_le_of_prime_lem hx hy hz h' ((t.left fun q => f q.2).left Prod.fst)
  have s₃ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
      (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)) ≤ a :=
    core_arithmetic_le_of_prime_lem_82 hx hy hz h (t.right f)
  have s₄ := core_arithmetic_le_of_prime_lem hx hy hz h' t (x := x) (A := E)
  rw [IsMvpolyPolyEqPred34] at s₁ s₂
  rw [dist_comm] at s₁ s₂
  linarith [dist_triangle4 (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z))
    (y D ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)),
    dist_triangle (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z))
        (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z))
      (y D ⊞₂ (x E ⊞₂ z))]

end Arithmetic2.E.CoreArithmeticNs4020

end

end
