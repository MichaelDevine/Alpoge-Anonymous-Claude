import Proofs.CoreArithmetic.CoreArithmeticNs4020DefsMatrixLinearNs1420
import Proofs.ConvexMeasure.ConvexMeasureNs1282SurjZmodLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart2

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open Arithmetic2.ConvexMeasureBoxNs (ConvexMeasureSitesNs coeff_abs_eq_zero_lem IsConvexMeasureLePred coreArithmeticDef_1504)

private theorem core_arithmetic_eq_of_prime_lem_126 {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} {η l : ℝ}
    (L : WittSubspaceNs138 D η l) (j : ℕ) : IsAbsPropPred L 0 j = L.G j := by
  cases j <;> rfl

private theorem log_exp_le_lem_174 {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 3) : 0 ≤ absDef_16 η :=
  Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))

theorem core_arithmetic_prop_lem_1586 (h_step_hyp_22446 : IsCoreArithmeticLePred426) (h_step_hyp_35164 : IsLogLePred70) (h_step_hyp_48036 : CoreArithmeticNs3414) :
    IsAbsExistsPred244 := by
  intro K A d C n a s _ _ _ 𝒮 T hA adm j hj round V submoduleDef_50 hV
  have hs : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24 s := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_328 s adm.ok
  obtain ⟨h_step_hyp_62130, h_step_hyp_36868, -, unit, h_step_hyp_40628, h_step_hyp_59140, -, -⟩ := h_step_hyp_35164 adm
  obtain ⟨y, eqv, sum_ne_zero_of_abs_lem, lifts⟩ := round
  have ht := hs.t
  have hl := hs.lam
  have matrix_eq_zero_lem_168 := hs.J
  have h_log_ne_zero_hyp := hs.idealNormIdealDiscrDef_2
  have hbase : 1 ≤ s.ArtinGaloisStruct12 n 10 := Nat.ceil_pos.2 (pow_pos (by nlinarith) _)
  obtain ⟨u, hu, lift⟩ := lifts V submoduleDef_50 fun ω => (hV ω).trans (by
    exact_mod_cast Chain2.convex_measure_eventually_lem_94 hbase (by unfold ex; omega))
  have h_le_hyp_14288 : (1 : ℝ) ≤ card_le_lem_296 n a s := by exact_mod_cast h_step_hyp_62130
  have hΘ : 1 ≤ wittSubspaceDef_534 a s := by linarith
  have hε0 : 0 < expDef_4 n a s := hs.convex_measure_lt_lem_126 _
  have hinv : (coeff_abs_eq_zero_lem s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have prop_fld_734 : expDef_4 n a s ≤ 1 := pow_le_one₀ (by positivity) hinv
  have hsq : expDef_4 n a s ≤ √(coeff_abs_eq_zero_lem s * expDef_4 n a s) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h_le_hyp_3498 : wittSubspaceDef_534 a s ^ j ≤ wittSubspaceDef_534 a s ^ n := pow_le_pow_right₀ hΘ hj
  have h_step_hyp_61424 : 0 ≤ wittSubspaceDef_534 a s ^ j * √(coeff_abs_eq_zero_lem s * expDef_4 n a s) := by positivity
  have h_step_hyp_27632 : wittSubspaceDef_534 a s ^ j * √(coeff_abs_eq_zero_lem s * expDef_4 n a s) * wittSubspaceDef_534 a s ≤ 1 := by
    rw [← unit, pow_succ]
    have := mul_le_mul_of_nonneg_right h_le_hyp_3498 (Real.sqrt_nonneg (coeff_abs_eq_zero_lem s * expDef_4 n a s))
    nlinarith
  have h_step_hyp_4904 : 0 < coreArithmeticDef_1504 s a := hs.convex_measure_lt_lem_126 a
  have val_fld_2826 : coreArithmeticDef_1504 s a ≤ 1 := pow_le_one₀ (by positivity) hinv
  have h_step_hyp_35400 : coeff_abs_eq_zero_lem s ^ a * coreArithmeticDef_1504 s a = 1 := by
    rw [Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504, ← mul_pow, mul_inv_cancel₀ (by linarith), one_pow]
  have hId : wittSubspaceDef_534 a s * coreArithmeticDef_1504 s a ^ 2 = coeff_abs_eq_zero_lem s ^ 2 := by
    calc wittSubspaceDef_534 a s * coreArithmeticDef_1504 s a ^ 2 = coeff_abs_eq_zero_lem s ^ 2 * (coeff_abs_eq_zero_lem s ^ a * coreArithmeticDef_1504 s a) ^ 2 := by rw [wittSubspaceDef_534]; ring
      _ = coeff_abs_eq_zero_lem s ^ 2 := by rw [h_step_hyp_35400]; ring
  have hXE : wittSubspaceDef_534 a s ^ j * √(coeff_abs_eq_zero_lem s * expDef_4 n a s) * 10000 ≤ coreArithmeticDef_1504 s a ^ 2 := by
    have : wittSubspaceDef_534 a s ^ j * √(coeff_abs_eq_zero_lem s * expDef_4 n a s) * coeff_abs_eq_zero_lem s ^ 2 ≤ coreArithmeticDef_1504 s a ^ 2 := by
      rw [← hId]; nlinarith
    nlinarith
  have h_le_hyp_8060 : wittSubspaceDef_534 a s ^ j * expDef_4 n a s ≤ wittSubspaceDef_534 a s ^ j * √(coeff_abs_eq_zero_lem s * expDef_4 n a s) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have matrix_linear_ne_zero_lem_686 : a + 1 ≤ K.al := by
    have := adm.exponent
    have := Nat.le_mul_of_pos_right (12 * a + 12) (show 0 < n + 1 by omega)
    omega
  have h_step_hyp_4898 : 100 ≤ coreArithmeticDef_1504 s a * s.lam := by
    have := adm.ok.convex_measure_le_lem_1586 matrix_linear_ne_zero_lem_686
    rw [pow_succ] at this
    nlinarith
  have h_le_hyp_3994 : wittSubspaceDef_534 a s ^ j ≤ s.lam := by
    rw [wittSubspaceDef_534, ← pow_mul]
    refine adm.ok.convex_measure_le_lem_1586 ?_
    have := adm.exponent
    have := Nat.mul_le_mul (show 2 * a + 2 ≤ 12 * a + 12 by omega) (show j ≤ n + 1 by omega)
    omega
  have key : ∀ p : PolynomialRingsNs922 10 s.J, (IsConvexMeasureLePred118 (wittSubspaceDef_534 a s ^ j * √(coeff_abs_eq_zero_lem s * expDef_4 n a s) * s.lam) (fun E => s.idealNormIdealDiscrDef_2 • (T.low p).G j E) (y p) ∧
      (IsConvexMeasureLePred118 (wittSubspaceDef_534 a s ^ j * √(coeff_abs_eq_zero_lem s * expDef_4 n a s) * s.lam) (y p) fun E => s.idealNormIdealDiscrDef_2 • IsAbsPropPred (T.high p) (j - j) j E) ∧
      ∀ E, MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (absDef_564 (y p E)) ≤ 2 * (wittSubspaceDef_534 a s ^ j * expDef_4 n a s * s.lam)) →
      ∀ E, MatrixLinearNs1134 E → dist (y p E) (s.idealNormIdealDiscrDef_2 • (T.low p).G j E) ≤ 3 / 5 * coreArithmeticDef_1504 s a * s.lam := by
    rintro p ⟨lo, up, nu⟩ E hE
    rw [Nat.sub_self, core_arithmetic_eq_of_prime_lem_126] at up
    have h_le_hyp_11142 : 0 ≤ IsConvexMeasureLePred s := by unfold IsConvexMeasureLePred; positivity
    have h_le_hyp_11420 : IsConvexMeasureLePred s ≤ 1 := pow_le_one₀ (by positivity) hinv
    have h_eq_hyp_4822 : (2 : ℝ) / card_le_lem_296 n a s ≤ 2 := div_le_self (by norm_num) h_le_hyp_14288
    have mvpoly_poly_ideal_exists_lem_42 : 0 ≤ absDef_16 (coreArithmeticDef_1002 n a s) :=
      log_exp_le_lem_174 (add_nonneg h_le_hyp_11142 (by positivity)) (show IsConvexMeasureLePred s + 2 / card_le_lem_296 n a s ≤ 3 by linarith)
    have hn : (n : ℝ) + 1 ≤ coeff_abs_eq_zero_lem s := (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_4334 n).trans adm.ok.1
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    have h_le_hyp_8274 : (j : ℝ) * IsConvexMeasureLePred s ≤ 1 :=
      calc (j : ℝ) * IsConvexMeasureLePred s ≤ coeff_abs_eq_zero_lem s * (coeff_abs_eq_zero_lem s)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) h_le_hyp_11142
        _ = (coeff_abs_eq_zero_lem s)⁻¹ := by field_simp
        _ ≤ 1 := hinv
    have matrix_linear_eq_lem_2540 := h_step_hyp_48036 (T.high p) (T.low p) (h_step_hyp_22446 adm p).2.2.1 (h_step_hyp_22446 adm p).2.1
      ((mul_le_mul_of_nonneg_right hj' mvpoly_poly_ideal_exists_lem_42).trans h_step_hyp_59140)
      ((mul_le_mul_of_nonneg_left hs.core_arithmetic_le_lem_3084 (Nat.cast_nonneg j)).trans h_le_hyp_8274) (eqv p) lo up nu E hE
    have hdiff : (j : ℝ) * (absDef_16 (coreArithmeticDef_1002 n a s) - absDef_16 (IsConvexMeasureLePred s)) ≤ coreArithmeticDef_1504 s a ^ 2 / 4 := by
      rcases le_total 0 (absDef_16 (coreArithmeticDef_1002 n a s) - absDef_16 (IsConvexMeasureLePred s)) with h | h
      · exact (mul_le_mul_of_nonneg_right hj' h).trans h_step_hyp_40628
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) h]
    obtain ⟨D, hD⟩ : ∃ D, D = dist (y p E) (s.idealNormIdealDiscrDef_2 • (T.low p).G j E) := ⟨_, rfl⟩
    rw [← hD] at matrix_linear_eq_lem_2540 ⊢
    rw [h_log_ne_zero_hyp] at matrix_linear_eq_lem_2540
    set X := wittSubspaceDef_534 a s ^ j * √(coeff_abs_eq_zero_lem s * expDef_4 n a s)
    have h_ne_zero_hyp_608 : 0 ≤ s.lam := by linarith [sq_nonneg (coeff_abs_eq_zero_lem s)]
    have hν : X * s.lam + 2 * (wittSubspaceDef_534 a s ^ j * expDef_4 n a s * s.lam) ≤ 3 * X * s.lam := by
      linarith [mul_le_mul_of_nonneg_right h_le_hyp_8060 h_ne_zero_hyp_608]
    have hX1 : X ≤ 1 := by linarith [pow_le_one₀ (n := 2) h_step_hyp_4904.le val_fld_2826]
    have h₂ : (X * s.lam + 2 * (wittSubspaceDef_534 a s ^ j * expDef_4 n a s * s.lam)) *
        (4 * s.lam + (X * s.lam + 2 * (wittSubspaceDef_534 a s ^ j * expDef_4 n a s * s.lam))) ≤
        3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) :=
      mul_le_mul hν (by linarith) (by positivity) (by positivity)
    have h₃ : 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) ≤ s.lam ^ 2 * (21 / 10000 * coreArithmeticDef_1504 s a ^ 2) :=
      calc 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) = s.lam ^ 2 * (12 * X + 9 * X ^ 2) := by ring
        _ ≤ s.lam ^ 2 * (21 * X) := mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hX1 h_step_hyp_61424]) (sq_nonneg _)
        _ ≤ s.lam ^ 2 * (21 / 10000 * coreArithmeticDef_1504 s a ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have h₄ := mul_le_mul_of_nonneg_left hdiff (sq_nonneg s.lam)
    have : D ^ 2 ≤ (3 / 5 * coreArithmeticDef_1504 s a * s.lam) ^ 2 :=
      calc _ ≤ s.lam ^ 2 * (coreArithmeticDef_1504 s a ^ 2 / 4) + s.lam ^ 2 * (21 / 10000 * coreArithmeticDef_1504 s a ^ 2) := by linarith
        _ ≤ (3 / 5 * coreArithmeticDef_1504 s a * s.lam) ^ 2 := by linarith [sq_nonneg (coreArithmeticDef_1504 s a * s.lam)]
    exact (pow_le_pow_iff_left₀ (hD ▸ dist_nonneg) (by positivity) two_ne_zero).1 this
  have h_ne_zero_hyp_608 : 0 < s.lam := by linarith [mul_pos (by linarith : (0 : ℝ) < coeff_abs_eq_zero_lem s) (by linarith : (0 : ℝ) < coeff_abs_eq_zero_lem s)]
  have h_ne_zero_hyp_96 : s.idealNormIdealDiscrDef_2 ≠ 0 := fun e => by rw [e, NNReal.coe_zero] at h_log_ne_zero_hyp; linarith
  have core_arithmetic_eq_lem_3856 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 (9 * wittSubspaceDef_534 a s ^ j * expDef_4 n a s + 9 * wittSubspaceDef_534 a s ^ j * expDef_4 n a s)
      (wittSubspaceDef_534 a s ^ j * expDef_4 n a s + 3 / 5 * coreArithmeticDef_1504 s a) (s.idealNormIdealDiscrDef_2⁻¹ • u) (fun p => (𝒮 p).T.G j) V := by
    refine ConvexMeasureNs2124.mono (ConvexMeasureNs2124.core_arithmetic_eq_lem_264 lift sum_ne_zero_of_abs_lem) le_rfl ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have h₁ := key p hp₂ _ (ConvexMeasureNs1282.convex_measure_le_lem_882 hj hE.1)
    rw [← (𝒮 p).prime_iff_lem_38, ConvexMeasureIncNs.convex_measure_eq_zero_lem_566] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add (hp₁ E hE) h₁)
    have h₃ := CoreArithmeticNs3666.convex_measure_eq_zero_lem s.idealNormIdealDiscrDef_2 (A.primeDef_126 p.1 (s.idealNormIdealDiscrDef_2⁻¹ • u)) ((𝒮 p).convexMeasureDef_4 ((𝒮 p).T.G j E))
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320, smul_smul, mul_inv_cancel₀ h_ne_zero_hyp_96, one_smul, h_log_ne_zero_hyp, ← MatrixLinearNs110.convex_measure_eq_lem_6320, T.link p j] at h₃
    show dist _ ((𝒮 p).convexMeasureDef_4 ((𝒮 p).T.G j E)) ≤ _
    rw [T.link p j]
    exact le_of_mul_le_mul_left (h₃.ge.trans (h₂.trans_eq (by ring))) h_ne_zero_hyp_608
  have val_fld_1674 : coreArithmeticDef_1504 s a ^ 2 ≤ coreArithmeticDef_1504 s a := pow_le_of_le_one h_step_hyp_4904.le val_fld_2826 two_ne_zero
  have h_le_hyp_13602 : 100 * coreArithmeticDef_1504 s a ≤ 1 := hs.convex_measure_le_lem_4186 adm.accuracy
  obtain ⟨G, hG, matrixDef_102⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_exists_lem_458 (n := n) hA (le_refl 10) 1
    (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))) s adm.ok 𝒮 _ _ _ _ _ _ V (fun p E hE =>
      ⟨((𝒮 p).T.prop_fld_1926 _ hj E hE).2, Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 (Arithmetic2.ConvexMeasureBoxNs.prime_le_lem n) s adm.ok (𝒮 p).T j hj E hE,
        (((𝒮 p).T.convex_measure_le_lem_3974 _ hj).coreArithmeticDef_824 E hE).integrable_integral_eq_of_tendsto_lem⟩) submoduleDef_50 (by linarith) (by linarith) (hu.smul hA s.idealNormIdealDiscrDef_2⁻¹) core_arithmetic_eq_lem_3856
  have hti : s.convexMeasureDef_126 1 * (coreArithmeticDef_1504 s a * s.lam) = coreArithmeticDef_1504 s a := by
    rw [show s.convexMeasureDef_126 1 * (coreArithmeticDef_1504 s a * s.lam) = coreArithmeticDef_1504 s a * (s.lam * s.convexMeasureDef_126 1) by ring, hs.convex_measure_eq_lem_3304, mul_one]
  have h_le_hyp_12980 := mul_le_mul_of_nonneg_left h_step_hyp_4898 (hs.convex_measure_le_lem_2670 1).le
  refine ⟨G, hG.mono le_rfl ?_, matrixDef_102.mono (by linarith) (by linarith)⟩
  rw [NNReal.coe_inv, h_log_ne_zero_hyp]
  calc s.lam⁻¹ * (3 * wittSubspaceDef_534 a s ^ j * s.lam ^ 255) ≤ s.lam⁻¹ * (3 * s.lam * s.lam ^ 255) := by gcongr
    _ = 3 * s.lam ^ 255 := by field_simp
    _ ≤ s.lam * s.lam ^ 255 := by gcongr; linarith [hs.matrix_linear_mem_of_mvpoly_poly_lem_134]
    _ = s.lam ^ 256 := by ring
end Arithmetic2.E.CoreArithmeticNs4020
