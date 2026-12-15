module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.SchemesCurvesNs564Prod2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs498

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem core_arithmetic_eq_lem_22174 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
      (Fintype.card R.ArtinGaloisNs1844 : ℝ) ≤ R.Z ∧ R.logCardDef ≤ R.Z := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_le_hyp_6298 _ convexMeasureDef_830 primitiveElementConstant c B => ⟨8, fun ArtinGaloisNs846 R hx => ?_⟩⟩
  have hx1 : (1 : ℝ) ≤ ArtinGaloisNs846.x := by linarith
  have hx0 : (0 : ℝ) < ArtinGaloisNs846.x := by linarith
  have ha := R.prop_fld_306
  have h_step_hyp_61424 : 0 ≤ ArtinGaloisNs846.x ^ a := Real.rpow_nonneg hx0.le _
  have h_le_hyp_8760 : ArtinGaloisNs846.x ^ a ≤ ArtinGaloisNs846.x ^ (a + 3) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have deriv_coeff_nat_deg_le_lem_6 : 8 * ArtinGaloisNs846.x ^ (a + 3) ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := by
    have h1 : ArtinGaloisNs846.x ^ (4 * (a + 30)) = ArtinGaloisNs846.x ^ (a + 3) * ArtinGaloisNs846.x ^ (3 * a + 117) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have h2 : ArtinGaloisNs846.x ^ (1 : ℝ) ≤ ArtinGaloisNs846.x ^ (3 * a + 117) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [Real.rpow_one] at h2
    rw [h1]
    have : 0 ≤ ArtinGaloisNs846.x ^ (a + 3) := Real.rpow_nonneg hx0.le _
    nlinarith
  have polynomial_rings_eq_lem_1442 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_4.one_lt.le
  have h_le_hyp_11334 : (8 : ℝ) ≤ R.q₀ := by
    have hE : (1 : ℝ) ≤ (a + 12) * cH + 10 * (a + 8) := by
      have : (0 : ℝ) ≤ (a + 12) * cH := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith
    calc (8 : ℝ) ≤ ArtinGaloisNs846.x := hx
      _ = ArtinGaloisNs846.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ArtinGaloisNs846.x ^ ((a + 12) * cH + 10 * (a + 8)) := Real.rpow_le_rpow_of_exponent_le hx1 hE
      _ ≤ R.q₀ := R.prop_fld_724
  have h_step_hyp_11456 : (2 : ℝ) ≤ Real.log R.q₀ := by
    have h_dvd_hyp_98 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    have := Real.log_le_log (by norm_num) h_le_hyp_11334
    linarith
  have h_lt_hyp_1782 : 0 < R.coreArithmeticDef_826 := by
    unfold ArtinGaloisNs1672.coreArithmeticDef_826
    exact div_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) ArtinGaloisNs846.prop_fld_2004) (by exact_mod_cast R.val_fld_2190)
  have h_le_hyp_4180 : R.coreArithmeticDef_826 ≤ 1 / 10 := by
    unfold ArtinGaloisNs1672.coreArithmeticDef_826
    have : ArtinGaloisNs846.η / R.M₀ ≤ ArtinGaloisNs846.η :=
      div_le_self (le_trans (Real.rpow_pos_of_pos hx0 _).le ArtinGaloisNs846.prop_fld_2004) (by exact_mod_cast R.val_fld_2190)
    linarith [ArtinGaloisNs846.prop_fld_1322]
  have hpc : (R.poly_coeff_mem_of_mvpoly_lem : ℝ) ≤ 3 * R.schemeSchemeDef_22 := convex_measure_le_lem_2990 h_lt_hyp_1782 h_le_hyp_4180 (by simpa [ArtinGaloisNs1672.schemeSchemeDef_22] using h_step_hyp_11456)
  have h_coeff_eq_hyp_48 : R.schemeSchemeDef_22 = Real.log R.q₀ := rfl
  have hlq : Real.log R.q₀ ≤ R.q₀ := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < R.q₀)]
  have hcard : (Fintype.card R.ArtinGaloisNs1844 : ℝ) = ArtinGaloisNs846.N + ArtinGaloisNs846.I * R.poly_coeff_mem_of_mvpoly_lem := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hP : (Fintype.card R.ArtinGaloisNs1844 : ℝ) ≤ 4 * ArtinGaloisNs846.x ^ a * R.q₀ := by
    rw [hcard]
    have h_cont_hyp_62 : (R.poly_coeff_mem_of_mvpoly_lem : ℝ) ≤ 3 * R.q₀ := by linarith
    have h_le_hyp_4798 : (0 : ℝ) ≤ R.poly_coeff_mem_of_mvpoly_lem := Nat.cast_nonneg _
    have h1 : (ArtinGaloisNs846.N : ℝ) + ArtinGaloisNs846.I * R.poly_coeff_mem_of_mvpoly_lem ≤ ArtinGaloisNs846.x ^ a + ArtinGaloisNs846.x ^ a * (3 * R.q₀) :=
      add_le_add ArtinGaloisNs846.exp_le_lem_612 (mul_le_mul ArtinGaloisNs846.matrix_linear_mem_lem_1192 h_cont_hyp_62 h_le_hyp_4798 h_step_hyp_61424)
    nlinarith [mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_1442 h_step_hyp_61424]
  have IsConvexMeasureExistsPred82 : ArtinGaloisNs846.x ^ (4 * (a + 30)) * R.q₀ ≤ R.Z := by
    have hg : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    have hq : (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := le_self_pow₀ polynomial_rings_eq_lem_1442 (by omega)
    have := R.card_le_fld_14
    have hxp : 0 ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    nlinarith [mul_le_mul_of_nonneg_left hq hxp]
  have h_coeff_ne_zero_hyp_32 : (0 : ℝ) ≤ R.q₀ := by linarith
  have h_le_hyp_844 : 0 ≤ ArtinGaloisNs846.x ^ (a + 3) := Real.rpow_nonneg hx0.le _
  have hmid : 4 * ArtinGaloisNs846.x ^ a * R.q₀ ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) * R.q₀ := by
    nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_8760 h_coeff_ne_zero_hyp_32, mul_le_mul_of_nonneg_right deriv_coeff_nat_deg_le_lem_6 h_coeff_ne_zero_hyp_32,
      mul_nonneg h_le_hyp_844 h_coeff_ne_zero_hyp_32]
  have hd : (Fintype.card ArtinGaloisNs846.w.D : ℝ) ≤ ArtinGaloisNs846.x := by
    have hdc : (Fintype.card ArtinGaloisNs846.w.D : ℝ) ≤ ArtinGaloisNs846.w.artinGaloisDef_1328 := ArtinGaloisNs846.w.val_fld_6436.convex_measure_le_lem_1108
    have polynomial_rings_eq_lem_148 := ArtinGaloisNs846.prime_val_lt_lem_2.artin_galois_le_lem_1856
    have h_step_hyp_15620 : Real.log ArtinGaloisNs846.x ≤ ArtinGaloisNs846.x := by linarith [Real.log_le_sub_one_of_pos hx0]
    rcases le_or_gt 1 ArtinGaloisNs846.w.artinGaloisDef_1328 with h1 | h1
    · have : ArtinGaloisNs846.w.artinGaloisDef_1328 ≤ ArtinGaloisNs846.w.artinGaloisDef_1328 ^ 10 := le_self_pow₀ h1 (by norm_num)
      linarith
    · linarith
  refine ⟨by linarith, ?_⟩
  have hx3 : ArtinGaloisNs846.x ^ (a + 3) = ArtinGaloisNs846.x ^ a * ArtinGaloisNs846.x ^ 3 := by
    rw [Real.rpow_add hx0]; congr 1; exact_mod_cast Real.rpow_natCast ArtinGaloisNs846.x 3
  have hP0 : (0 : ℝ) ≤ Fintype.card R.ArtinGaloisNs1844 := Nat.cast_nonneg _
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card ArtinGaloisNs846.w.D := Nat.cast_nonneg _
  have h_log_lt_hyp_62 : 0 ≤ Real.log ArtinGaloisNs846.q := le_trans (sq_nonneg _) ArtinGaloisNs846.log_le_fld_28
  have h4 : 0 ≤ 4 * ArtinGaloisNs846.x ^ a * R.q₀ := by positivity
  have hH : R.logCardDef ≤ 4 * ArtinGaloisNs846.x ^ a * R.q₀ * ArtinGaloisNs846.x * (2 * ArtinGaloisNs846.x ^ 2) := by
    unfold ArtinGaloisNs1672.logCardDef
    exact mul_le_mul (mul_le_mul hP hd core_arithmetic_exists_lem_828 h4) ArtinGaloisNs846.log_eventually_lem_2 h_log_lt_hyp_62 (mul_nonneg h4 hx0.le)
  have h_dvd_hyp_98 : 4 * ArtinGaloisNs846.x ^ a * R.q₀ * ArtinGaloisNs846.x * (2 * ArtinGaloisNs846.x ^ 2) = 8 * ArtinGaloisNs846.x ^ (a + 3) * R.q₀ := by
    rw [hx3]; ring
  nlinarith [mul_le_mul_of_nonneg_right deriv_coeff_nat_deg_le_lem_6 h_coeff_ne_zero_hyp_32]

end ArtinDedekindLSeries.ArtinGaloisNs498
