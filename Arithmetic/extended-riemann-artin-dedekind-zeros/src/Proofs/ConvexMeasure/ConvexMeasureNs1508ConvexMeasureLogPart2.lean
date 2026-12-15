module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureNs848
public import Proofs.MatrixLinear.AnalyticZeroFreeArtinGaloisMatrix
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasure428
import Proofs.MatrixLinear.MatrixLinearNs2062MatrixLinearMatrix
import Proofs.CoreArithmetic.AnalyticZeroFreeLineCoreArithmeticEq
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart32
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearLePart4
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart8
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEqCoprimePart2
import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
import Proofs.ConvexMeasure.LiftDataInj48Part2
import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4
import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1508

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.MatrixLinearNs2062

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

open Classical in
theorem convex_measure_prop_of_log_inj_lem_8 {sc : CoreArithmeticNs3364} {Γ : Type} [Fintype Γ] {k : ℕ} (hk : 0 < k) (h_mem_hyp_2636 : (k : ℝ) ≤ sc.T)
    {ν : Fin k → ℤ} (hν : Function.Injective ν) {Hn : ℝ} (h_le_hyp_10888 : 1 ≤ Hn) (h_step_hyp_12624 : ∀ v, |(ν v : ℝ)| ≤ Hn)
    (h_log_hyp_368 : Real.log Hn ≤ sc.T) {pt : ℤ × ℤ} (matrix_linear_exists_lem_288 : IsInjNeZeroPred ν pt) (h_abs_hyp_172 : |(pt.1 : ℝ)| ≤ Hn ∧ |(pt.2 : ℝ)| ≤ Hn)
    {t : ℝ≥0} (ht : 1 ≤ t) {R₁ D₁ o : ℝ} (hR₁ : 1 ≤ R₁) (h_le_hyp_11480 : 0 ≤ D₁) (ho : 0 ≤ o) (h_le_hyp_1830 : o ≤ 1) {R : ℕ}
    (hR : (t : ℝ) * (R₁ + o) + 4 ≤ R) (hR' : (R : ℝ) ≤ t * (R₁ + o) + 5)
    (hΛ : ((t : ℝ) * (R₁ + D₁ + 1) * sc.T) ^ 100 ≤ sc.ω.Λ) (z : Fin k → ConvexMeasureNs1988 w Γ) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X)
    (hz : ∀ v, w.ConvexMeasureNs14 ((z v).Y X) R₁ D₁ o) :
    ∃ r : w.A.M.F, IsRat w.d r (R₁ + o + 10) (((t : ℝ) * (R₁ + D₁ + 1) * sc.T) ^ 10) ∧
      dist r ((polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R z).Y X) ≤ o + 10 / t ∧
      sc.ω.ConvexMeasureNs2124 (1 / sc.T) fun P =>
        (Function.Injective fun v => ((ν v : ℤ) : PrimeZmodPrimeStruct P)) →
        ∀ s : PrimeZmodPrimeStruct P, (∀ v, s ≠ ((ν v : ℤ) : PrimeZmodPrimeStruct P)) → s * (pt.2 : PrimeZmodPrimeStruct P) = (pt.1 : PrimeZmodPrimeStruct P) →
        ∀ (y : Fin k → (w.A.res P).M.F) (z' : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F),
          (∀ v, z' (((ν v : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) = t • y v) →
          dist (w.A.primeDef_126 P r) (((k : ℝ≥0) * t)⁻¹ • convexMeasureDef_844 (P : ℕ)
              (Finset.univ.image fun v => (((ν v : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) z' (s : OnePoint (PrimeZmodPrimeStruct P))) ≤
            (∑ v, (dist (w.A.primeDef_126 P ((z v).Y X)) (y v) + |(y v).integrable_integral_eq_of_tendsto_lem|)) / k + o + 10 / t := by
  classical
  generalize h_step_hyp_22732 : (t : ℝ) * (R₁ + D₁ + 1) * sc.T = M at hΛ ⊢
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by linarith
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < (t : ℝ) := by linarith
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have log_height_finrank_le_lem_62 : ∀ v, ArtinDedekindLSeries.PolynomialRingsNs52.WittSubspaceNs42 (z v) R₁ D₁ o := fun v => convex_measure_prop_lem_428 (z v) X hX (hz v)
  obtain ⟨hasDerivDef_8, hzI, hfin, h_step_hyp_24056, hdist, -⟩ := convex_measure_prop_of_inj_lem_6 hk hν ht (R₀ := R) log_height_finrank_le_lem_62 hR X hX
  set submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => matrixDef_26 (ν v) with h_ne_zero_hyp_186
  have diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1 := fun v => det_inj_ne_zero_lem_2 (ν v)
  have hap : Pairwise fun v v' => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0 ≠ 0 := convex_measure_ne_of_inj_lem hν
  set h_step_hyp_32478 : ℕ := ⌈Hn⌉₊ with h_le_hyp_1880
  have h_le_hyp_3378 : Hn ≤ (h_step_hyp_32478 : ℝ) := Nat.le_ceil Hn
  have h_le_hyp_12112 : (h_step_hyp_32478 : ℝ) ≤ Hn + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have h_le_hyp_14760 : 1 ≤ h_step_hyp_32478 := by exact_mod_cast (show (1 : ℝ) ≤ h_step_hyp_32478 by linarith)
  have hH : ∀ v, matrixMatrixDef_2 (submoduleZmodDef_2 v) ≤ h_step_hyp_32478 := by
    intro v
    have h1 : (ν v).natAbs ≤ h_step_hyp_32478 := by
      have h2 : ((ν v).natAbs : ℝ) ≤ h_step_hyp_32478 := by
        rw [Nat.cast_natAbs, Int.cast_abs]; exact (h_step_hyp_12624 v).trans h_le_hyp_3378
      exact_mod_cast h2
    unfold matrixMatrixDef_2
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, j⟩ := q
    fin_cases i <;> fin_cases j <;> simp [h_ne_zero_hyp_186, matrixDef_26] <;> omega
  have hp : IsCoprime pt.1 pt.2 := Int.isCoprime_iff_gcd_eq_one.mpr matrix_linear_exists_lem_288.1
  have hoff : ∀ v, submoduleZmodDef_2 v 0 0 * pt.1 + submoduleZmodDef_2 v 0 1 * pt.2 ≠ 0 := by
    intro v h
    apply matrix_linear_exists_lem_288.2 v
    simp [h_ne_zero_hyp_186, matrixDef_26] at h
    linarith
  have h_eq_hyp_7622 : PlacedTensorLiouville.ht pt ≤ Real.log h_step_hyp_32478 := by
    unfold PlacedTensorLiouville.ht
    have a1 : (pt.1.natAbs : ℝ) ≤ h_step_hyp_32478 := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h_abs_hyp_172.1.trans h_le_hyp_3378
    have a2 : (pt.2.natAbs : ℝ) ≤ h_step_hyp_32478 := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h_abs_hyp_172.2.trans h_le_hyp_3378
    have hmax : ((max pt.1.natAbs pt.2.natAbs : ℕ) : ℝ) ≤ h_step_hyp_32478 := by
      push_cast; exact max_le a1 a2
    rcases Nat.eq_zero_or_pos (max pt.1.natAbs pt.2.natAbs) with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast h_le_hyp_14760)
    · exact Real.log_le_log (by exact_mod_cast h0) hmax
  have h_norm_le_hyp_128 : (1 : ℝ) ≤ (t : ℝ) * (R₁ + D₁ + 1) := one_le_mul_of_one_le_of_one_le core_arithmetic_eq_lem_1284 (by linarith)
  have h_step_hyp_10942 : sc.T ≤ M := h_step_hyp_22732 ▸ le_mul_of_one_le_left val_fld_2864.le h_norm_le_hyp_128
  have hM1 : 100 ≤ M := hT.trans h_step_hyp_10942
  have h_le_hyp_9560 : (2 : ℝ) ≤ (t : ℝ) * (R₁ + D₁ + 1) := by
    nlinarith [mul_nonneg (sub_nonneg.2 core_arithmetic_eq_lem_1284) (show (0 : ℝ) ≤ R₁ + D₁ + 1 - 2 by linarith)]
  have h_step_hyp_50432 : 2 * sc.T ≤ M := h_step_hyp_22732 ▸ mul_le_mul_of_nonneg_right h_le_hyp_9560 val_fld_2864.le
  have val_fld_1746 : M ≤ M ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h_le_hyp_1344 : 100 ≤ M ^ 3 := hM1.trans val_fld_1746
  have hδ : 1 / M ^ 3 ≤ 1 / sc.T := one_div_le_one_div_of_le val_fld_2864 (h_step_hyp_10942.trans val_fld_1746)
  have hδ₁ : 1 / sc.T ≤ 1 := by rw [div_le_one val_fld_2864]; linarith
  have h_log_le_hyp_776 : Real.log h_step_hyp_32478 ≤ 1 + sc.T := by
    have h1 : Real.log h_step_hyp_32478 ≤ Real.log (2 * Hn) :=
      Real.log_le_log (by exact_mod_cast h_le_hyp_14760) (by linarith)
    have h2 : Real.log (2 * Hn) = Real.log 2 + Real.log Hn :=
      Real.log_mul (by norm_num) (by linarith)
    have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have h_log_hyp_218 : Real.log h_step_hyp_32478 ≤ M ^ 3 := by linarith
  have h_step_hyp_14068 : (0 : ℝ) ≤ R₁ + o := by linarith
  have h_step_hyp_35234 : (R : ℝ) ≤ 6 * ((t : ℝ) * (R₁ + D₁ + 1)) := by
    have h1 : (t : ℝ) * (R₁ + o) ≤ (t : ℝ) * (R₁ + D₁ + 1) := by
      apply mul_le_mul_of_nonneg_left _ matrix_linear_exists_lem_1318.le; linarith
    linarith
  have h_le_hyp_14672 : (k : ℝ) * R ≤ 6 * M := by
    calc (k : ℝ) * R ≤ sc.T * (6 * ((t : ℝ) * (R₁ + D₁ + 1))) :=
          mul_le_mul h_mem_hyp_2636 h_step_hyp_35234 (Nat.cast_nonneg _) val_fld_2864.le
      _ = 6 * M := by rw [← h_step_hyp_22732]; ring
  have hM2 : (6 : ℝ) ≤ M ^ 2 := by nlinarith [hM1]
  have hρ : (k : ℝ) * R ≤ M ^ 3 :=
    h_le_hyp_14672.trans (by calc 6 * M ≤ M ^ 2 * M := mul_le_mul_of_nonneg_right hM2 (by linarith)
      _ = M ^ 3 :=     by ring)
  have h_sum_hyp_326 : ∑ v, w.d.D (hasDerivDef_8 v) ≤ M := by
    calc ∑ v, w.d.D (hasDerivDef_8 v) ≤ ∑ _v : Fin k, (t : ℝ) * D₁ := Finset.sum_le_sum fun v _ => h_step_hyp_24056 v
      _ = k * ((t : ℝ) * D₁) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ sc.T * ((t : ℝ) * (R₁ + D₁ + 1)) := by
          apply mul_le_mul h_mem_hyp_2636 _ (by positivity) val_fld_2864.le
          apply mul_le_mul_of_nonneg_left _ matrix_linear_exists_lem_1318.le; linarith
      _ = M := by rw [← h_step_hyp_22732]; ring
  have hB : ∑ v, w.d.D (hasDerivDef_8 v) ≤ M ^ 3 := h_sum_hyp_326.trans val_fld_1746
  have h_eq_hyp_8132 : (M ^ 3) ^ 20 ≤ sc.ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hΛ
  obtain ⟨h_step_hyp_35148, h_step_hyp_46990, h_step_hyp_12258, h_finite_hyp_38, h_step_hyp_56812⟩ :=
    matrix_linear_prop_of_matrix_det_lem_44 w.witt_subspace_eq_of_mvpoly_poly_lem_350 sc.ω h_le_hyp_1344 hδ hδ₁ submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap hH hp hoff h_le_hyp_14760 h_log_hyp_218 hzI hfin hρ hB h_eq_hyp_8132
  set artinGaloisDef_144 := (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap hasDerivDef_8 R hzI).convex_measure_eq_lem_120 (primeDef pt) with hF0
  set c : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hc
  have h_step_hyp_41694 : (c : ℝ) = ((k : ℝ) * t)⁻¹ := by rw [hc]; push_cast; ring
  have core_arithmetic_eq_lem_17526 : (0 : ℝ) < (k : ℝ) * t := by positivity
  have hc1 : ((k : ℝ) * t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1284)
  have h_eq_hyp_8354 : ∀ v, |(hasDerivDef_8 v).integrable_integral_eq_of_tendsto_lem| ≤ (t : ℝ) * o + 4 := by
    intro v
    have h1 := FilteredRingGrading.abs_le_lem_2170 hm (hasDerivDef_8 v) (t • (z v).Y X)
    rw [FilteredRingGrading.integral_le_lem_12, (z v).mean X hX, mul_zero, sub_zero] at h1
    exact h1.trans (hdist v)
  have h_lt_hyp_1316 := IsRat.smul w.witt_subspace_eq_of_mvpoly_poly_lem_350 (IsRat.matrix_linear_eq_lem_3254 w.witt_subspace_eq_of_mvpoly_poly_lem_350 h_step_hyp_35148 h_step_hyp_46990) c
  refine ⟨c • artinGaloisDef_144.matrix_linear_eq_lem_3254, h_lt_hyp_1316.mono ?_ ?_, ?_, ?_⟩
  ·
    have polynomial_rings_exists_lem_126 : |artinGaloisDef_144.integrable_integral_eq_of_tendsto_lem| ≤ k * ((t : ℝ) * o + 4) := by
      rw [h_step_hyp_12258]
      calc |∑ v, (hasDerivDef_8 v).integrable_integral_eq_of_tendsto_lem| ≤ ∑ v, |(hasDerivDef_8 v).integrable_integral_eq_of_tendsto_lem| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _v : Fin k, ((t : ℝ) * o + 4) := Finset.sum_le_sum fun v _ => h_eq_hyp_8354 v
        _ = k * ((t : ℝ) * o + 4) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h_step_hyp_41694]
    have hto : (t : ℝ) * o ≤ t := by simpa using mul_le_mul_of_nonneg_left h_le_hyp_1830 matrix_linear_exists_lem_1318.le
    calc ((k : ℝ) * t)⁻¹ * (k * R + |artinGaloisDef_144.integrable_integral_eq_of_tendsto_lem|) ≤ ((k : ℝ) * t)⁻¹ * (k * R + k * ((t : ℝ) * o + 4)) := by
          gcongr
      _ = (R + t * o + 4) / t := by field_simp; ring
      _ ≤ R₁ + o + 10 := by
          rw [div_le_iff₀ matrix_linear_exists_lem_1318]
          linarith
  ·
    have h_lt_hyp_346 : (1 : ℝ) ≤ R := by
      have := mul_nonneg matrix_linear_exists_lem_1318.le h_step_hyp_14068; linarith
    have h_le_hyp_11782 : (t : ℝ) * (R₁ + D₁ + 1) ≤ M :=
      h_step_hyp_22732 ▸ le_mul_of_one_le_right (by linarith) (by linarith)
    have h_lt_hyp_172 : (0 : ℝ) < h_step_hyp_32478 := by exact_mod_cast h_le_hyp_14760
    have h_le_hyp_14870 : (1 : ℝ) ≤ h_step_hyp_32478 := by exact_mod_cast h_le_hyp_14760
    have h_log_abs_hyp_6 : Real.log (2 * h_step_hyp_32478 * k * R) ≤ 9 * M := by
      rw [Real.log_mul (mul_pos (mul_pos two_pos h_lt_hyp_172) core_arithmetic_exists_lem_758).ne' (ne_of_gt (by linarith)),
        Real.log_mul (mul_pos two_pos h_lt_hyp_172).ne' core_arithmetic_exists_lem_758.ne', Real.log_mul (by norm_num) h_lt_hyp_172.ne']
      have h1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      have h2 : Real.log k ≤ k - 1 := Real.log_le_sub_one_of_pos core_arithmetic_exists_lem_758
      have h3 : Real.log R ≤ R - 1 := Real.log_le_sub_one_of_pos (by linarith)
      linarith
    have h_le_hyp_11342 : 0 ≤ PlacedTensorLiouville.ht pt := Real.log_natCast_nonneg _
    have h_le_hyp_4022 : 0 ≤ Real.log (2 * h_step_hyp_32478 * k * R) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) h_le_hyp_14870) schemes_curves_mem_lem_272) h_lt_hyp_346)
    have hsq : ((k : ℝ) * R) ^ 2 ≤ 36 * M ^ 2 := by
      calc ((k : ℝ) * R) ^ 2 ≤ (6 * M) ^ 2 := pow_le_pow_left₀ (by positivity) h_le_hyp_14672 2
        _ = 36 * M ^ 2 := by ring
    have h_le_hyp_15338 : PlacedTensorLiouville.ht pt ≤ M := by linarith
    have e1 : ((k : ℝ) * R) ^ 2 * PlacedTensorLiouville.ht pt ≤ 36 * M ^ 3 := by
      calc ((k : ℝ) * R) ^ 2 * PlacedTensorLiouville.ht pt ≤ 36 * M ^ 2 * M := mul_le_mul hsq h_le_hyp_15338 h_le_hyp_11342 (by positivity)
        _ = 36 * M ^ 3 := by ring
    have e2 : 2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * h_step_hyp_32478 * k * R) ≤ 648000 * M ^ 3 := by
      calc 2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * h_step_hyp_32478 * k * R)
          = 2000 * (((k : ℝ) * R) ^ 2 * Real.log (2 * h_step_hyp_32478 * k * R)) := by ring
        _ ≤ 2000 * (36 * M ^ 2 * (9 * M)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hsq h_log_abs_hyp_6 h_le_hyp_4022 (by positivity)) (by norm_num)
        _ = 648000 * M ^ 3 := by ring
    have hbound : w.d.D artinGaloisDef_144 ≤ 648037 * M ^ 3 := by linarith
    have h_le_hyp_2344 : (10 : ℝ) ^ 6 ≤ M ^ 7 := by
      calc (10 : ℝ) ^ 6 ≤ 100 ^ 7 := by norm_num
        _ ≤ M ^ 7 := pow_le_pow_left₀ (by norm_num) hM1 7
    have hB0 : 0 ≤ 648037 * M ^ 3 := by positivity
    rw [h_step_hyp_41694]
    calc ((k : ℝ) * t)⁻¹ * w.d.D artinGaloisDef_144 ≤ ((k : ℝ) * t)⁻¹ * (648037 * M ^ 3) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ ≤ 1 * (648037 * M ^ 3) := mul_le_mul_of_nonneg_right hc1 hB0
      _ ≤ 10 ^ 6 * M ^ 3 := by linarith
      _ ≤ M ^ 7 * M ^ 3 := mul_le_mul_of_nonneg_right h_le_hyp_2344 (by positivity)
      _ = M ^ 10 := by ring
  ·
    have h_step_hyp_39942 : (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap hasDerivDef_8 R hzI).MatrixLinearNs2764 (primeDef pt) := convex_measure_prop_of_matrix_det_lem_2 diff_det_eq_of_matrix_lem_6 hap hp hoff hasDerivDef_8 R hzI
    have h_eq_hyp_2526 : (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap hasDerivDef_8 R hzI).matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef pt) = artinGaloisDef_144 := ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 _ h_step_hyp_39942
    have hd := ConvexMeasureNs2026.sum_le_lem_754 (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap hasDerivDef_8 R hzI) (injDef_34 hν t R z X) rfl (primeDef pt) h_step_hyp_39942.1
    rw [h_eq_hyp_2526] at hd
    have val_fld_5684 : ∀ v, dist (hasDerivDef_8 v) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (z v).Y X)) ≤ (t : ℝ) * o + 5 := by
      intro v
      rw [dist_comm]
      have core_arithmetic_eq_lem_15176 : dist (t • (z v).Y X) (hasDerivDef_8 v) ≤ (t : ℝ) * o + 4 := by rw [dist_comm]; exact hdist v
      have := matrix_linear_le_lem_546 (w := w) (x := t • (z v).Y X) (matrix_linear_le_lem_470 (hzI v)) core_arithmetic_eq_lem_15176
      linarith
    have hsum : ∑ v, dist ((matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap hasDerivDef_8 R hzI).z v) ((injDef_34 hν t R z X).z v) ≤
        k * ((t : ℝ) * o + 5) := by
      calc _ ≤ ∑ _v : Fin k, ((t : ℝ) * o + 5) := Finset.sum_le_sum fun v _ => val_fld_5684 v
        _ = k * ((t : ℝ) * o + 5) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 := FilteredRingGrading.abs_le_lem_1176 hm artinGaloisDef_144 ((injDef_34 hν t R z X).matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef pt))
    show dist (c • artinGaloisDef_144.matrix_linear_eq_lem_3254) (c • ((injDef_34 hν t R z X).matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef pt)).matrix_linear_eq_lem_3254) ≤ o + 10 / t
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, h_step_hyp_41694]
    calc ((k : ℝ) * t)⁻¹ * dist artinGaloisDef_144.matrix_linear_eq_lem_3254 ((injDef_34 hν t R z X).matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef pt)).matrix_linear_eq_lem_3254
        ≤ ((k : ℝ) * t)⁻¹ * (k * ((t : ℝ) * o + 5)) :=
          mul_le_mul_of_nonneg_left (h1.trans (hd.trans hsum)) (by positivity)
      _ = o + 5 / t := by field_simp
      _ ≤ o + 10 / t := by
          have : (5 : ℝ) / t ≤ 10 / t := div_le_div_of_nonneg_right (by norm_num) matrix_linear_exists_lem_1318.le
          linarith
  ·
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω h_step_hyp_56812 le_rfl ?_
    intro P _ hP h_inj_hyp_136 s h_step_hyp_24082 h_step_hyp_42032 y z' hz'
    have h_inj_hyp_164 : Function.Injective fun v => (((ν v : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) :=
      fun a b h => h_inj_hyp_136 (OnePoint.coe_injective h)
    have artin_galois_le_lem_3434 : ∀ v, mvpolyPolySumDef_34 (submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (((ν v : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) = 0 := by
      intro v
      show mvpolyPolySumDef_34 (submoduleZmodDef_2 v) (((ν v : ℤ) : PrimeZmodPrimeStruct P), 1) = 0
      simp [mvpolyPolySumDef_34, h_ne_zero_hyp_186, matrixDef_26]
    have hsr : (s : OnePoint (PrimeZmodPrimeStruct P)) ∉ Set.range fun v => (((ν v : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) := by
      rintro ⟨v, core_arithmetic_eq_lem_15176⟩
      exact h_step_hyp_24082 v (OnePoint.coe_injective core_arithmetic_eq_lem_15176).symm
    have polynomial_rings_eq_lem_5442 : (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (s : OnePoint (PrimeZmodPrimeStruct P))).1 * (pt.2 : PrimeZmodPrimeStruct P) =
        (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (s : OnePoint (PrimeZmodPrimeStruct P))).2 * (pt.1 : PrimeZmodPrimeStruct P) := by
      show s * (pt.2 : PrimeZmodPrimeStruct P) = 1 * (pt.1 : PrimeZmodPrimeStruct P)
      rw [one_mul]; exact h_step_hyp_42032
    have h := hP _ h_inj_hyp_164 artin_galois_le_lem_3434 _ hsr polynomial_rings_eq_lem_5442 z'
    simp only [hz'] at h
    have e1 : ∀ v, dist (w.A.primeDef_126 P (hasDerivDef_8 v)) (t • y v) ≤
        ((t : ℝ) * o + 4) + t * dist (w.A.primeDef_126 P ((z v).Y X)) (y v) := by
      intro v
      calc dist (w.A.primeDef_126 P (hasDerivDef_8 v)) (t • y v)
          ≤ dist (w.A.primeDef_126 P (hasDerivDef_8 v)) (w.A.primeDef_126 P (t • (z v).Y X)) +
            dist (w.A.primeDef_126 P (t • (z v).Y X)) (t • y v) := dist_triangle _ _ _
        _ ≤ ((t : ℝ) * o + 4) + t * dist (w.A.primeDef_126 P ((z v).Y X)) (y v) := by
            gcongr
            · exact (convex_measure_le_lem_2554 P _ _).trans (hdist v)
            · rw [MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    have e2 : |∑ v, (t • y v).integrable_integral_eq_of_tendsto_lem| ≤ t * ∑ v, |(y v).integrable_integral_eq_of_tendsto_lem| := by
      simp only [FilteredRingGrading.integral_le_lem_12]
      rw [← Finset.mul_sum, abs_mul, NNReal.abs_eq]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) t.2
    have matrix_linear_eq_lem_9940 : ∑ v, dist (w.A.primeDef_126 P (hasDerivDef_8 v)) (t • y v) ≤
        k * ((t : ℝ) * o + 4) + t * ∑ v, dist (w.A.primeDef_126 P ((z v).Y X)) (y v) := by
      calc _ ≤ ∑ v, (((t : ℝ) * o + 4) + t * dist (w.A.primeDef_126 P ((z v).Y X)) (y v)) :=
            Finset.sum_le_sum fun v _ => e1 v
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Finset.mul_sum]
    rw [Finset.sum_add_distrib]
    set ArtinGaloisNs818 := ∑ v, dist (w.A.primeDef_126 P ((z v).Y X)) (y v)
    set CoreArithmeticNs3798 := ∑ v, |(y v).integrable_integral_eq_of_tendsto_lem|
    have h_mem_hyp_2734 : (1 : ℝ) ≤ sc.T := by linarith
    have h_eq_hyp_322 : ((k : ℝ) * t)⁻¹ * (k * ((t : ℝ) * o + 4) + t * ArtinGaloisNs818 + 1 / sc.T + t * CoreArithmeticNs3798) ≤
        (ArtinGaloisNs818 + CoreArithmeticNs3798) / k + o + 10 / t := by
      have matrix_linear_eq_lem_662 : ((k : ℝ) * t)⁻¹ * (k * ((t : ℝ) * o + 4) + t * ArtinGaloisNs818 + 1 / sc.T + t * CoreArithmeticNs3798) =
          o + 4 / t + (ArtinGaloisNs818 + CoreArithmeticNs3798) / k + 1 / (k * t * sc.T) := by field_simp; ring
      have matrix_linear_eq_lem_8308 : (t : ℝ) ≤ k * t * sc.T := by
        calc (t : ℝ) = t * 1 := by ring
          _ ≤ t * (k * sc.T) := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le schemes_curves_mem_lem_272 h_mem_hyp_2734) matrix_linear_exists_lem_1318.le
          _ = k * t * sc.T := by ring
      have core_arithmetic_eq_lem_18972 : 1 / ((k : ℝ) * t * sc.T) ≤ 1 / t := one_div_le_one_div_of_le matrix_linear_exists_lem_1318 matrix_linear_eq_lem_8308
      have h_eq_hyp_5750 : 4 / (t : ℝ) + 1 / t ≤ 10 / t := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) matrix_linear_exists_lem_1318.le
      rw [matrix_linear_eq_lem_662]; linarith
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_zero_lem, h_step_hyp_41694]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h_eq_hyp_322
    linarith [h, e2, matrix_linear_eq_lem_9940]

end ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1508
