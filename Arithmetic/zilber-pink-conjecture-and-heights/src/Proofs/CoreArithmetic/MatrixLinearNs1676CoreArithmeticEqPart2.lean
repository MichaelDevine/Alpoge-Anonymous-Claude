import Proofs.MatrixLinear.MatrixLinearNs1676MatrixIff70
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearEqPart3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676
open Matrix Complex
open W hiding IsPolynomialRingsEqPred1054 ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)
open CoreArithmeticNs3740 hiding IsCoprimeMemPred4 IsMeasurableAbsEqZeroPred IsMatrixLinearExistsPred560 IsLinIndepExistsPred22 IsMatrixLinearEqPred862 IsMatrixLinearExistsPred36
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 ConvexMeasureNs412)
theorem core_arithmetic_eq_lem_23918 : IsMatrixLinearEqPred1398 := by
  intro hS hD η hη D₀ y₀ t₀ h_eq_hyp_4572 n
  obtain ⟨cS, τS, -, hS'⟩ := hS η hη D₀ y₀ t₀ h_eq_hyp_4572 n
  obtain ⟨cont_deriv_norm_eq_lem_4, hD'⟩ := hD n
  refine ⟨(2 * cS + 10) * (cont_deriv_norm_eq_lem_4 + 2) * (cS + 1), (), trivial, ?_⟩
  intro D ι X t h_step_hyp_29232 hn hBC h_step_hyp_10822 Γ Y B h_step_hyp_5480 k k₀ κ f u₀ hk₀ hB hT h_step_hyp_41426 h_ne_zero_hyp_810 h_step_hyp_27206
  have diff_det_eq_of_matrix_lem_6 : |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ (X : ℤ) := by unfold IsMatrixPrimeNormExistsPred4 at hBC; exact hBC.2.2.2.2.1
  have h_step_hyp_3686 := hD' D X hn h_step_hyp_29232 diff_det_eq_of_matrix_lem_6
  have hSc := hS' D ι X t h_step_hyp_29232 hn hBC h_step_hyp_10822 Γ Y B h_step_hyp_5480
  have h_step_hyp_61688 : cS + 1 ≤ (2 * cS + 10) * (cont_deriv_norm_eq_lem_4 + 2) * (cS + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  have core_arithmetic_exists_lem_758 : 0 < k₀ := by omega
  have hK : 0 < k₀ + k := by omega
  have h_le_hyp_15204 : cS ≤ k₀ + k := by omega
  have hsB : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  have h_exists_hyp_268 : ∀ (K κ' : ℕ) (C : ℝ) (w : IsPolynomialRingsEqPred490 D.n ℝ → ℂ), 0 < K → 1 ≤ C → CoreArithmeticStepNs2 D Γ 1 K w →
      (∀ y ∈ D.X, norm_integral_eq_of_measurable_lem D K w y ≤ C) → ∀ y ∈ D.X, ¬ MatrixLinearReductionNs D ((X + Y + 1 + K + κ' + 2) ^ cont_deriv_norm_eq_lem_4) y →
        norm_integral_eq_of_measurable_lem D K w y ≤ C * Real.exp (-(κ' : ℝ)) := by
    intro K κ' C w hK0 hC hw hwb y hy h_step_hyp_7972
    have val_fld_5594 : 0 < C := by linarith
    have prop_fld_2238 : ‖((C : ℂ))⁻¹‖ = C⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg val_fld_5594.le]
    have hb : ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 1), norm_integral_eq_of_measurable_lem D K ((C : ℂ)⁻¹ • w) y ≤ 1 := by
      intro y hy
      rw [norm_eq_lem_242, prop_fld_2238]
      exact (inv_mul_le_iff₀ val_fld_5594).mpr (by linarith [hwb y (matrix_linear_iff_lem_488.mp hy)])
    have := h_step_hyp_3686 Γ Y 1 1 K κ' ((C : ℂ)⁻¹ • w) h_step_hyp_5480 (matrix_eq_lem_1518 D) (mul_one _) matrix_exp_le_lem hK0
      (matrix_linear_prop_lem_356 hw _) hb y (matrix_linear_iff_lem_488.mpr hy) h_step_hyp_7972
    rw [norm_eq_lem_242, prop_fld_2238] at this
    exact (inv_mul_le_iff₀ val_fld_5594).mp this
  have h_not_hyp_182 : ∀ y, ¬ MatrixLinearReductionNs D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ cont_deriv_norm_eq_lem_4) y →
      ¬ MatrixLinearReductionNs D ((X + Y + 1 + k₀ + (2 * κ + 2 * cS + 3) + 2) ^ cont_deriv_norm_eq_lem_4) y := by
    intro y h h'
    exact h (matrix_linear_eq_lem_4398 (Nat.pow_le_pow_left (by omega) _) h')
  have h_step_hyp_29198 : ∀ i l, SchemesCurvesNs922 D B (t i) l → ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), norm_integral_eq_of_measurable_lem D k (f i l) y ≤ 1 := by
    unfold IsMatrixLinearLePred70 CoreArithmeticNs186 at h_step_hyp_41426; exact h_step_hyp_41426
  have h_ideal_mem_hyp_64 : ∀ i l, SchemesCurvesNs922 D B (t i) l → ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), norm_integral_eq_of_measurable_lem D (k₀ + k) (u₀ * f i l) y ≤ 1 := by
    intro i l hl y hy
    rw [matrix_linear_eq_lem_5634]
    have a := h_step_hyp_27206 y (matrix_linear_le_lem_350 hy)
    have b := h_step_hyp_29198 i l hl y hy
    have c0 := matrix_linear_eq_zero_lem_1386 D k₀ u₀ y
    have c1 := matrix_linear_eq_zero_lem_1386 D k (f i l) y
    nlinarith
  have h_step_hyp_2866 : ∀ i l, SchemesCurvesNs922 D B (t i) l → ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l),
      ¬ MatrixLinearReductionNs D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ cont_deriv_norm_eq_lem_4) y →
        norm_integral_eq_of_measurable_lem D (k₀ + k) (u₀ * f i l) y ≤ Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) := by
    intro i l hl y hy h_step_hyp_7972
    rw [matrix_linear_eq_lem_5634]
    have a := h_exists_hyp_268 k₀ (2 * κ + 2 * cS + 3) 1 u₀ core_arithmetic_exists_lem_758 le_rfl h_ne_zero_hyp_810 h_step_hyp_27206 y (matrix_linear_le_lem_350 hy) (h_not_hyp_182 y h_step_hyp_7972)
    have b := h_step_hyp_29198 i l hl y hy
    have c1 := matrix_linear_eq_zero_lem_1386 D k (f i l) y
    rw [one_mul] at a
    calc norm_integral_eq_of_measurable_lem D k₀ u₀ y * norm_integral_eq_of_measurable_lem D k (f i l) y ≤ Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) * 1 :=
          mul_le_mul a b c1 (Real.exp_pos _).le
      _ = _ := mul_one _
  have h_step_hyp_8726 : WittSubspaceNs580 D (coreArithmeticDef_224 ι y₀) t η Γ B (B ^ cS) (k₀ + k) (fun i l => u₀ * f i l) :=
    matrix_linear_eq_lem_13000 (matrix_linear_prop_lem_1260 hT (Nat.pow_le_pow_right hsB (by omega))) h_ne_zero_hyp_810
  have h_step_hyp_11636 : (X + Y + (k₀ + k) + (X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ cont_deriv_norm_eq_lem_4 + 2) ^ cS ≤ B :=
    le_trans (matrix_linear_le_lem_2402 (X + Y) k k₀ κ cS cont_deriv_norm_eq_lem_4) hB
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ((cS : ℝ) + 1) * Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) := ⟨_, rfl⟩
  try have h_eq_hyp_5898 := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.eq hE
  have PolynomialRingsNs1206 : 0 ≤ E := by rw [hE]; positivity
  have hnum : Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) + 2 * E ≤ (2⁻¹ : ℝ) ^ (2 * κ) := by
    rw [hE]; exact exp_le_lem_364 cS κ
  have key : ∀ j, j ≤ 2 * κ → ∃ v, CoreArithmeticStepNs2 D Γ 1 (k₀ + k) v ∧
      (∀ i l, SchemesCurvesNs922 D B (t i) l → ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), norm_integral_eq_of_measurable_lem D (k₀ + k) (u₀ * f i l - v) y ≤ (2⁻¹ : ℝ) ^ j) ∧
      (∀ y ∈ D.X, ¬ MatrixLinearReductionNs D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ cont_deriv_norm_eq_lem_4) y →
        norm_integral_eq_of_measurable_lem D (k₀ + k) v y ≤ (2 - 2 * (2⁻¹ : ℝ) ^ j) * E) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨0, matrix_linear_le_lem_686, fun i l hl y hy => ?_, fun y _ _ => ?_⟩
      · rw [sub_zero, pow_zero]; exact h_ideal_mem_hyp_64 i l hl y hy
      · rw [matrix_linear_eq_zero_lem_970]; simp
    | succ j ih =>
      intro hj
      obtain ⟨v, core_arithmetic_eq_lem_15176, hv1, matrix_linear_eq_lem_4296⟩ := ih (by omega)
      have h_eq_hyp_1070 := matrix_linear_eq_lem_1892 h_step_hyp_8726 core_arithmetic_eq_lem_15176 ((2 : ℂ) ^ j)
      have h_step_hyp_63388 : IsMatrixLinearLePred70 D t B (k₀ + k) (fun i l => (2 : ℂ) ^ j • (u₀ * f i l - v)) 1 := by
        unfold IsMatrixLinearLePred70 CoreArithmeticNs186
        intro i l hl y hy
        rw [norm_eq_lem_242, norm_pow, Complex.norm_ofNat]
        have := hv1 i l hl y hy
        calc (2 : ℝ) ^ j * norm_integral_eq_of_measurable_lem D (k₀ + k) (u₀ * f i l - v) y ≤ 2 ^ j * (2⁻¹ : ℝ) ^ j :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = 1 := by rw [← mul_pow]; norm_num
      obtain ⟨u, hu, combinatoricsGraphDef_132, hu2⟩ := hSc (k₀ + k) _ _ h_le_hyp_15204 h_step_hyp_11636 h_eq_hyp_1070 h_step_hyp_63388
      unfold CoreArithmeticNs186 at hu2
      have h_step_hyp_39884 : ∀ y ∈ D.X, ¬ MatrixLinearReductionNs D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ cont_deriv_norm_eq_lem_4) y →
          norm_integral_eq_of_measurable_lem D (k₀ + k) u y ≤ E := by
        intro y hy h_step_hyp_7972
        rw [hE]
        have hc0 : (0 : ℝ) ≤ cS := Nat.cast_nonneg cS
        exact h_exists_hyp_268 (k₀ + k) (2 * κ + 2 * cS + 3) ((cS : ℝ) + 1) u hK (by linarith) hu
          (fun y hy => by linarith [combinatoricsGraphDef_132 y hy]) y hy h_step_hyp_7972
      have p0 : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ j := by positivity
      have hn2 : ‖((2 : ℂ)⁻¹) ^ j‖ = (2⁻¹ : ℝ) ^ j := by rw [norm_pow, norm_inv, Complex.norm_ofNat]
      refine ⟨v + ((2 : ℂ)⁻¹) ^ j • u, matrix_linear_prop_lem_600 core_arithmetic_eq_lem_15176 (matrix_linear_prop_lem_356 hu _), fun i l hl y hy => ?_,
        fun y hy h_step_hyp_7972 => ?_⟩
      · by_cases h_step_hyp_7972 : MatrixLinearReductionNs D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ cont_deriv_norm_eq_lem_4) y
        · have h2 : norm_integral_eq_of_measurable_lem D (k₀ + k) (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y ≤ 1 / 2 := hu2 i l hl y hy h_step_hyp_7972
          have e : (u₀ * f i l - (v + ((2 : ℂ)⁻¹) ^ j • u)) y =
              (-((2 : ℂ)⁻¹) ^ j) * (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y := by
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
            have : ((2 : ℂ)⁻¹) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
            linear_combination (-(u₀ y * f i l y - v y)) * this
          have hn : norm_integral_eq_of_measurable_lem D (k₀ + k) (u₀ * f i l - (v + ((2 : ℂ)⁻¹) ^ j • u)) y =
              (2⁻¹ : ℝ) ^ j * norm_integral_eq_of_measurable_lem D (k₀ + k) (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y := by
            unfold norm_integral_eq_of_measurable_lem; rw [e, norm_mul, norm_neg, hn2]; ring
          rw [hn, pow_succ]
          exact mul_le_mul_of_nonneg_left (h2.trans (by norm_num)) p0
        · have a := h_step_hyp_2866 i l hl y hy h_step_hyp_7972
          have b := matrix_linear_eq_lem_4296 y (matrix_linear_le_lem_350 hy) h_step_hyp_7972
          have c := h_step_hyp_39884 y (matrix_linear_le_lem_350 hy) h_step_hyp_7972
          have s1 := matrix_linear_le_lem_1062 D (k₀ + k) (u₀ * f i l) (v + ((2 : ℂ)⁻¹) ^ j • u) y
          have s2 := matrix_linear_le_lem_808 D (k₀ + k) v (((2 : ℂ)⁻¹) ^ j • u) y
          rw [norm_eq_lem_242, hn2] at s2
          have deriv_coeff_nat_deg_le_lem_6 : (2⁻¹ : ℝ) ^ (2 * κ) ≤ (2⁻¹ : ℝ) ^ (j + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
          have witt_subspace_eq_lem_336 : (2⁻¹ : ℝ) ^ j * norm_integral_eq_of_measurable_lem D (k₀ + k) u y ≤ (2⁻¹ : ℝ) ^ j * E := mul_le_mul_of_nonneg_left c p0
          have core_arithmetic_exists_lem_182 : 0 ≤ (2⁻¹ : ℝ) ^ j * E := mul_nonneg p0 PolynomialRingsNs1206
          nlinarith
      · have b := matrix_linear_eq_lem_4296 y hy h_step_hyp_7972
        have c := h_step_hyp_39884 y hy h_step_hyp_7972
        have s2 := matrix_linear_le_lem_808 D (k₀ + k) v (((2 : ℂ)⁻¹) ^ j • u) y
        rw [norm_eq_lem_242, hn2] at s2
        have witt_subspace_eq_lem_336 : (2⁻¹ : ℝ) ^ j * norm_integral_eq_of_measurable_lem D (k₀ + k) u y ≤ (2⁻¹ : ℝ) ^ j * E := mul_le_mul_of_nonneg_left c p0
        rw [pow_succ]
        nlinarith
  obtain ⟨v, core_arithmetic_eq_lem_15176, hv1, -⟩ := key (2 * κ) le_rfl
  refine ⟨v, core_arithmetic_eq_lem_15176, ?_⟩
  unfold IsMatrixLinearLePred70 CoreArithmeticNs186
  intro i l hl y hy
  exact le_trans (hv1 i l hl y hy) (exp_le_lem_388 κ)
end PureShimura.MatrixLinearNs1676
