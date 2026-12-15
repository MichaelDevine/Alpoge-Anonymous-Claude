module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.ArtinDedekindLSeriesLogPrimeSum
public import Proofs.ArtinGalois.ArtinDedekindLSeriesAbelianHeightsLe
public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticEq
public import Proofs.ArtinGalois.ArtinGaloisNs1402HelpersArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs1402ArtinGaloisEq
public import Proofs.ConvexMeasure.ArtinGaloisNs1402LogExpIntegral
public import Proofs.ArtinGalois.ArtinGaloisNs1402ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs1402LogExpSqrt
public import Proofs.ArtinGalois.ArtinGaloisNs1402GaloisLe2
public import Proofs.ArtinGalois.ArtinGaloisNs1402ConvexMeasureEq

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1402

theorem schemes_curves_prop_lem_8 {ι κ : Type} [Fintype ι] (s : Finset κ) (MatrixLinearNs1980 MatrixLinearNs1362 IsSubmoduleAbsExistsPred44 h_step_hyp_31682 SmoothHypersurfaces : ι → ℝ) (wt IsArtinGaloisLtPred82 : κ → ℝ)
    (idx MatrixLinearNs1568 : κ → ι → ℝ) (I a₀ G n MatrixLinearNs2718 f prop_fld_1064 polynomialRingsDef_244 D contDef_18 lq h_step_hyp_48550 h_log_hyp_48 sqrtNormIntegralDef PolynomialRingsNs1400 NE t : ℝ)
    (hI : (Fintype.card ι : ℝ) = I) (hI0 : 0 ≤ I) (ha₀ : 0 < a₀) (hG : 0 < G) (ht : 0 < t)
    (h_le_hyp_7830 : 0 ≤ h_log_hyp_48) (h_step_hyp_62672 : 0 ≤ NE) (h_step_hyp_51080 : ∀ b, 0 ≤ MatrixLinearNs1362 b) (hwt : ∀ p ∈ s, 0 ≤ wt p)
    (h_card_hyp_132 : ∀ b, MatrixLinearNs1980 b + MatrixLinearNs1362 b * h_step_hyp_31682 b / G - polynomialRingsDef_244 ≤ SmoothHypersurfaces b)
    (h_sum_hyp_258 : ∀ b, G * n * MatrixLinearNs2718 - IsSubmoduleAbsExistsPred44 b - G * n * f * prop_fld_1064 ≤ h_step_hyp_31682 b)
    (h_step_hyp_34028 : ∀ b, SmoothHypersurfaces b = ∑ p ∈ s, wt p * idx p b)
    (matrix_linear_exists_of_mvpoly_poly_lem_80 : ∀ p ∈ s, ∀ b, a₀ * idx p b - IsArtinGaloisLtPred82 p ≤ MatrixLinearNs1568 p b)
    (h_eq_hyp_3334 : ∑ p ∈ s, wt p * ∑ b, MatrixLinearNs1568 p b ≤
      D - contDef_18 * a₀ * ∑ b, MatrixLinearNs1362 b + h_log_hyp_48 / 2 * a₀ * PolynomialRingsNs1400 + I * a₀ / (3 * t))
    (hr : lq - n * MatrixLinearNs2718 - h_step_hyp_48550 - h_log_hyp_48 ≤ contDef_18) (diff_on_diff_exists_lem_8 : h_step_hyp_48550 + h_log_hyp_48 + n * f * prop_fld_1064 ≤ sqrtNormIntegralDef)
    (hce : polynomialRingsDef_244 ≤ 1 / (3 * t)) (hfe : ∑ p ∈ s, wt p * IsArtinGaloisLtPred82 p ≤ a₀ / (3 * t)) (hsq : PolynomialRingsNs1400 ≤ G * NE) :
    ∑ b, MatrixLinearNs1980 b ≤ D / a₀ - lq * ∑ b, MatrixLinearNs1362 b + ∑ b, (MatrixLinearNs1362 b * IsSubmoduleAbsExistsPred44 b / G + sqrtNormIntegralDef * MatrixLinearNs1362 b) + G * h_log_hyp_48 * NE + I / t := by
  have h_sum_le_hyp_96 : 0 ≤ ∑ b, MatrixLinearNs1362 b := Finset.sum_nonneg fun b _ => h_step_hyp_51080 b
  have matrix_linear_eq_lem_9940 : ∑ b, ∑ p ∈ s, wt p * MatrixLinearNs1568 p b = ∑ p ∈ s, wt p * ∑ b, MatrixLinearNs1568 p b := by
    rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  have hS1 : a₀ * ∑ b, SmoothHypersurfaces b ≤ ∑ p ∈ s, wt p * ∑ b, MatrixLinearNs1568 p b + I * ∑ p ∈ s, wt p * IsArtinGaloisLtPred82 p := by
    have e1 : a₀ * ∑ b, SmoothHypersurfaces b = ∑ b, ∑ p ∈ s, wt p * (a₀ * idx p b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [h_step_hyp_34028 b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    have e2 : ∑ b, ∑ p ∈ s, wt p * (MatrixLinearNs1568 p b + IsArtinGaloisLtPred82 p) =
        ∑ p ∈ s, wt p * ∑ b, MatrixLinearNs1568 p b + I * ∑ p ∈ s, wt p * IsArtinGaloisLtPred82 p := by
      simp only [mul_add, Finset.sum_add_distrib, matrix_linear_eq_lem_9940, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hI]
    rw [e1, ← e2]
    exact Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_left (by linarith [matrix_linear_exists_of_mvpoly_poly_lem_80 p hp b]) (hwt p hp)
  have hS2 : a₀ * ∑ b, SmoothHypersurfaces b ≤ D - contDef_18 * a₀ * ∑ b, MatrixLinearNs1362 b + h_log_hyp_48 / 2 * a₀ * PolynomialRingsNs1400 + 2 * (I * a₀ / (3 * t)) := by
    have h1 := mul_le_mul_of_nonneg_left hfe hI0
    have e : I * (a₀ / (3 * t)) = I * a₀ / (3 * t) := by ring
    linarith
  have val_fld_3972 : ∑ b, SmoothHypersurfaces b ≤ D / a₀ - contDef_18 * ∑ b, MatrixLinearNs1362 b + h_log_hyp_48 / 2 * PolynomialRingsNs1400 + 2 * (I / (3 * t)) := by
    refine le_of_mul_le_mul_left ?_ ha₀
    have e : a₀ * (D / a₀ - contDef_18 * ∑ b, MatrixLinearNs1362 b + h_log_hyp_48 / 2 * PolynomialRingsNs1400 + 2 * (I / (3 * t))) =
        D - contDef_18 * a₀ * ∑ b, MatrixLinearNs1362 b + h_log_hyp_48 / 2 * a₀ * PolynomialRingsNs1400 + 2 * (I * a₀ / (3 * t)) := by
      field_simp
    rw [e]
    exact hS2
  have h_eq_hyp_4536 : ∀ b, MatrixLinearNs1980 b ≤ SmoothHypersurfaces b - n * MatrixLinearNs2718 * MatrixLinearNs1362 b + MatrixLinearNs1362 b * IsSubmoduleAbsExistsPred44 b / G + n * f * prop_fld_1064 * MatrixLinearNs1362 b + polynomialRingsDef_244 := by
    intro b
    have h2 : MatrixLinearNs1362 b * (G * n * MatrixLinearNs2718 - IsSubmoduleAbsExistsPred44 b - G * n * f * prop_fld_1064) ≤ MatrixLinearNs1362 b * h_step_hyp_31682 b :=
      mul_le_mul_of_nonneg_left (h_sum_hyp_258 b) (h_step_hyp_51080 b)
    have h3 : MatrixLinearNs1362 b * (G * n * MatrixLinearNs2718 - IsSubmoduleAbsExistsPred44 b - G * n * f * prop_fld_1064) / G ≤ MatrixLinearNs1362 b * h_step_hyp_31682 b / G :=
      div_le_div_of_nonneg_right h2 hG.le
    have e : MatrixLinearNs1362 b * (G * n * MatrixLinearNs2718 - IsSubmoduleAbsExistsPred44 b - G * n * f * prop_fld_1064) / G =
        n * MatrixLinearNs2718 * MatrixLinearNs1362 b - MatrixLinearNs1362 b * IsSubmoduleAbsExistsPred44 b / G - n * f * prop_fld_1064 * MatrixLinearNs1362 b := by
      field_simp
    linarith [h_card_hyp_132 b]
  have hsum : ∑ b, MatrixLinearNs1980 b ≤ ∑ b, SmoothHypersurfaces b - n * MatrixLinearNs2718 * ∑ b, MatrixLinearNs1362 b + ∑ b, MatrixLinearNs1362 b * IsSubmoduleAbsExistsPred44 b / G +
      n * f * prop_fld_1064 * ∑ b, MatrixLinearNs1362 b + I * polynomialRingsDef_244 := by
    have h := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => h_eq_hyp_4536 b
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hI] at h
    linarith
  have hr' : (lq - h_step_hyp_48550 - h_log_hyp_48) * ∑ b, MatrixLinearNs1362 b ≤ (contDef_18 + n * MatrixLinearNs2718) * ∑ b, MatrixLinearNs1362 b :=
    mul_le_mul_of_nonneg_right (by linarith) h_sum_le_hyp_96
  have hl' : (h_step_hyp_48550 + h_log_hyp_48 + n * f * prop_fld_1064) * ∑ b, MatrixLinearNs1362 b ≤ sqrtNormIntegralDef * ∑ b, MatrixLinearNs1362 b := mul_le_mul_of_nonneg_right diff_on_diff_exists_lem_8 h_sum_le_hyp_96
  have h_eq_hyp_4798 : I * polynomialRingsDef_244 ≤ I * (1 / (3 * t)) := mul_le_mul_of_nonneg_left hce hI0
  have h_sqrt_le_hyp_24 : h_log_hyp_48 / 2 * PolynomialRingsNs1400 ≤ G * h_log_hyp_48 * NE := by
    have h1 : h_log_hyp_48 / 2 * PolynomialRingsNs1400 ≤ h_log_hyp_48 / 2 * (G * NE) := mul_le_mul_of_nonneg_left hsq (by linarith)
    have h2 : 0 ≤ G * h_log_hyp_48 * NE := by positivity
    nlinarith
  have e1 : ∑ b, (MatrixLinearNs1362 b * IsSubmoduleAbsExistsPred44 b / G + sqrtNormIntegralDef * MatrixLinearNs1362 b) = ∑ b, MatrixLinearNs1362 b * IsSubmoduleAbsExistsPred44 b / G + sqrtNormIntegralDef * ∑ b, MatrixLinearNs1362 b := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have e2 : I / t = 3 * (I * (1 / (3 * t))) := by
    field_simp
  have matrix_linear_eq_lem_662 : 2 * (I / (3 * t)) = 2 * (I * (1 / (3 * t))) := by ring
  rw [e1]
  linarith

open Classical in
theorem card_ncard_le_lem_12 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B} {K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant : ℕ}
    (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant) (U : ℝ) (f : (L ≃ₐ[ℚ] L) → ℝ → ℝ) :
    IsLogExpPrimeLePred (idealDiscrPrimeDef L) K₀ ((R.q₀ : ℝ) ^ 2) U f f =
      ∑ p ∈ R.card_le_of_mvpoly_poly_lem_20, ArtinGaloisNs846.w.galoisLogCardDef p.1 * IsLogExpSumLePred2 (p.1.1.P : ℕ) (R.L' p).MatrixLinearNs718 ((R.q₀ : ℝ) ^ 2) U f := by
  rw [core_arithmetic_prop_of_log_prime_lem_8, R.log_prime_sum_lt_lem_2 (fun P c => IsLogExpSumLePred2 P c ((R.q₀ : ℝ) ^ 2) U f)]
  have hfl : ⌊(R.q₀ : ℝ) ^ 2⌋₊ = R.q₀ ^ 2 := by
    rw [← Nat.cast_pow, Nat.floor_natCast]
  rw [hfl]

end ArtinGaloisNs1402

open Classical in
theorem ArtinGaloisNs1672.ideal_exists_of_prime_lem (hH : AnalyticZeroFree.Field.Quantitative.IsExpGaloisExistsPred L) (hR : IsGaloisExistsPred6 L) (hC : ArtinGaloisNs2122 (idealDiscrPrimeDef L)) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
      ∑ b, IsLogPrimeSumLtPred2 (idealDiscrPrimeDef L) K₀ (Real.log ArtinGaloisNs846.x) (artinGaloisDef_1222 L ArtinGaloisNs846.η ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ArtinGaloisNs846.start ArtinGaloisNs846.ψ b) ≤
        ArtinGaloisNs846.D / (ArtinGaloisNs846.h * ArtinGaloisNs846.x) - Real.log ArtinGaloisNs846.q * ∑ b, sumIntegralDef_10 (Real.log ArtinGaloisNs846.x) (artinGaloisDef_1222 L ArtinGaloisNs846.η ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ArtinGaloisNs846.start ArtinGaloisNs846.ψ b) +
          ∑ b, (sumIntegralDef_10 (Real.log ArtinGaloisNs846.x) (artinGaloisDef_1222 L ArtinGaloisNs846.η ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ArtinGaloisNs846.start ArtinGaloisNs846.ψ b) *
              mass_2 (Real.log ArtinGaloisNs846.x) (artinGaloisDef_1222 L ArtinGaloisNs846.η ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ArtinGaloisNs846.start ArtinGaloisNs846.ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
            Real.log ArtinGaloisNs846.x ^ 2 * sumIntegralDef_10 (Real.log ArtinGaloisNs846.x) (artinGaloisDef_1222 L ArtinGaloisNs846.η ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ArtinGaloisNs846.start ArtinGaloisNs846.ψ b)) +
          Fintype.card (L ≃ₐ[ℚ] L) * Real.log Q *
            ∑ ν, (ArtinGaloisNs846.num ν : ℝ) ^ 2 * Real.exp (-((ArtinGaloisNs846.start ν : ℝ) * ArtinGaloisNs846.η)) + ArtinGaloisNs846.I / Real.sqrt ArtinGaloisNs846.x := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, hc₁⟩ := ArtinGaloisNs1672.abelian_heights_le_lem hH hR β₀ A a K₀ Q cH
  obtain ⟨c₂, hc₂⟩ := ArtinGaloisNs1672.core_arithmetic_eq_lem_24 (L := L) β₀ A a K₀ Q cH
  obtain ⟨C, hCK⟩ := hC K₀
  refine ⟨max c₁ c₂, fun h_le_hyp_6298 h_le_hyp_5986 convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₁ h_le_hyp_6298 (le_of_max_le_left h_le_hyp_5986) convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₂, hx₂⟩ := hc₂ h_le_hyp_6298 (le_of_max_le_right h_le_hyp_5986) convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₃, hx₃⟩ := ArtinGaloisNs1402.abelian_heights_le_lem_230 (L := L) β₀ A a K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant c B
  obtain ⟨x₄, h_dvd_hyp_48⟩ := ArtinGaloisNs1402.log_exp_sqrt_le_lem_2 (L := L) β₀ A a K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant c B C
  obtain ⟨x₅, h_le_hyp_10946⟩ := ArtinGaloisNs1402.card_sum_le_lem_166 (L := L) β₀ A a K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant c B
  refine ⟨max (max x₁ x₂) (max (max x₃ x₄) (max x₅ 2)), fun ArtinGaloisNs846 R hx => ?_⟩
  have hxa : max x₁ x₂ ≤ ArtinGaloisNs846.x := le_trans (le_max_left _ _) hx
  have hxb : max (max x₃ x₄) (max x₅ 2) ≤ ArtinGaloisNs846.x := le_trans (le_max_right _ _) hx
  have hx1 : x₁ ≤ ArtinGaloisNs846.x := le_trans (le_max_left _ _) hxa
  have hx2 : x₂ ≤ ArtinGaloisNs846.x := le_trans (le_max_right _ _) hxa
  have hx3 : x₃ ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxb
  have h_le_hyp_7894 : x₄ ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxb
  have h_eq_hyp_2324 : x₅ ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxb
  have h_le_hyp_3180 : (2 : ℝ) ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxb
  have polynomial_rings_eq_lem_148 := hx₁ ArtinGaloisNs846 R hx1
  obtain ⟨matrix_linear_exists_of_mvpoly_poly_lem_80, -⟩ := hx₂ ArtinGaloisNs846 R hx2
  have diff_on_diff_exists_lem_8 := hx₃ ArtinGaloisNs846 R hx3
  have hce := h_dvd_hyp_48 ArtinGaloisNs846 R h_le_hyp_7894
  have hfe := h_le_hyp_10946 ArtinGaloisNs846 R h_eq_hyp_2324
  have h_le_hyp_14506 : (1 : ℝ) ≤ ArtinGaloisNs846.x := by linarith
  have hxpos : 0 < ArtinGaloisNs846.x := by linarith
  have hT : (1 : ℝ) ≤ ArtinGaloisNs846.sc.T := by linarith [ArtinGaloisNs846.sc.artin_galois_le_lem_1846]
  have h_mem_hyp_1064 : (1 : ℝ) ≤ ArtinGaloisNs846.sc.T ^ c := one_le_pow₀ hT
  have hh : (1 : ℝ) ≤ ArtinGaloisNs846.h := le_trans h_mem_hyp_1064 ArtinGaloisNs846.prime_val_lt_lem_2.prop_fld_1688
  have ha₀ : 0 < ArtinGaloisNs846.a₀ := by
    show 0 < ArtinGaloisNs846.h * ArtinGaloisNs846.x
    exact mul_pos (by linarith) hxpos
  have hlo : 1 ≤ ArtinGaloisNs846.sc.lo :=
    le_trans (one_le_pow₀ (by nlinarith)) ArtinGaloisNs846.prime_val_lt_lem_2.convex_measure_le_lem_1784
  have hη : 0 < ArtinGaloisNs846.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) ArtinGaloisNs846.prop_fld_2004
  have h_step_hyp_23306 : 0 < R.coreArithmeticDef_826 := div_pos hη (by exact_mod_cast R.val_fld_2190)
  have hE : (1 : ℝ) < (a + 12) * cH + 10 * (a + 8) := by
    have : (1 : ℝ) ≤ cH := by exact_mod_cast R.prop_fld_356
    nlinarith [R.prop_fld_306]
  have hxq : ArtinGaloisNs846.x < R.q₀ := by
    calc ArtinGaloisNs846.x = ArtinGaloisNs846.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < ArtinGaloisNs846.x ^ ((a + 12) * cH + 10 * (a + 8)) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) hE
      _ ≤ R.q₀ := R.prop_fld_724
  have h_step_hyp_45838 : Real.log ArtinGaloisNs846.x < Real.log R.q₀ := Real.log_lt_log hxpos hxq
  have hq₀ : (0 : ℝ) < R.q₀ := by exact_mod_cast R.prime_fld_4.pos
  have IsConvexMeasureExistsPred82 : Real.exp (2 * Real.log R.q₀) ≤ (R.q₀ : ℝ) ^ 2 := by
    rw [show 2 * Real.log R.q₀ = Real.log ((R.q₀ : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring,
      Real.exp_log (by positivity)]
  have h_coeff_eq_hyp_48 : ∀ c p, 0 ≤ idealDiscrPrimeDef L c p := by
    intro c p
    unfold idealDiscrPrimeDef
    split_ifs <;> positivity
  have hF := fun b => ArtinGaloisNs1402.log_eq_zero_lem_46 R h_le_hyp_14506 b
  have h_step_hyp_51080 : ∀ b, 0 ≤ sumIntegralDef_10 (Real.log ArtinGaloisNs846.x) (ArtinGaloisNs846.CoreArithmeticNs2796 b) := fun b =>
    Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg (Real.log_nonneg h_le_hyp_14506)
      fun u _ => mul_nonneg ((hF b).1 τ u) (Real.exp_pos _).le
  have hwt : ∀ p ∈ R.card_le_of_mvpoly_poly_lem_20, 0 ≤ ArtinGaloisNs846.w.galoisLogCardDef p.1 := fun p _ => by
    show 0 ≤ Real.log (p.1.1.P : ℕ) / Fintype.card ArtinGaloisNs846.w.D
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hsq : (∑ ν : Fin ArtinGaloisNs846.N, ∑ τ, ∫ u in (0 : ℝ)..Real.log ArtinGaloisNs846.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) ≤
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ∑ ν, (ArtinGaloisNs846.num ν : ℝ) ^ 2 * Real.exp (-((ArtinGaloisNs846.start ν : ℝ) * ArtinGaloisNs846.η)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ν _ => ?_
    calc (∑ τ, ∫ u in (0 : ℝ)..Real.log ArtinGaloisNs846.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) ≤
          ∑ h_step_hyp_22570 : L ≃ₐ[ℚ] L, (ArtinGaloisNs846.num ν : ℝ) ^ 2 * Real.exp (-((ArtinGaloisNs846.start ν : ℝ) * ArtinGaloisNs846.η)) :=
          Finset.sum_le_sum fun τ _ => ArtinGaloisNs1402.log_exp_integral_le_lem h_le_hyp_14506 ν τ
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have key := ArtinGaloisNs1402.schemes_curves_prop_lem_8 (ι := Fin ArtinGaloisNs846.I) (κ := R.supp) R.card_le_of_mvpoly_poly_lem_20
    (fun b => IsLogPrimeSumLtPred2 (idealDiscrPrimeDef L) K₀ (Real.log ArtinGaloisNs846.x) (ArtinGaloisNs846.CoreArithmeticNs2796 b))
    (fun b => sumIntegralDef_10 (Real.log ArtinGaloisNs846.x) (ArtinGaloisNs846.CoreArithmeticNs2796 b)) (fun b => mass_2 (Real.log ArtinGaloisNs846.x) (ArtinGaloisNs846.CoreArithmeticNs2796 b))
    (fun b => ∑ τ, ∫ u in Real.log R.q₀..2 * Real.log R.q₀, IsWittSubspaceLtPred2 R.coreArithmeticDef_826 (Real.log R.q₀) ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 b) τ u)
    (fun b => IsLogExpPrimeLePred (idealDiscrPrimeDef L) K₀ ((R.q₀ : ℝ) ^ 2) (2 * Real.log R.q₀) (R.artinGaloisDef_890 b) (R.artinGaloisDef_890 b))
    (fun p => ArtinGaloisNs846.w.galoisLogCardDef p.1)
    (fun p => 8 * Fintype.card (L ≃ₐ[ℚ] L) * (ArtinGaloisNs846.sc.n : ℝ) ^ 2 * (R.L' p).expDef_24 ((R.L' p).CoreArithmeticNs2718 - (R.L' p).m₁) /
        (R.L' p).P * ((((⌈ArtinGaloisNs846.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * (R.L' p).artinGaloisDef_610 + 1 / (((R.L' p).N₁ : ℝ) - 1)))
    (fun p b => IsLogExpSumLePred2 (p.1.1.P : ℕ) (R.L' p).MatrixLinearNs718 ((R.q₀ : ℝ) ^ 2) (2 * Real.log R.q₀) (R.artinGaloisDef_890 b))
    (fun p b => (R.L' p).CoreArithmeticNs30 (R.sumDef_126 p.1 p.2 b))
    (ArtinGaloisNs846.I : ℝ) ArtinGaloisNs846.a₀ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) (ArtinGaloisNs846.sc.n : ℝ) (Real.log R.q₀) R.coreArithmeticDef_826
    (((ArtinGaloisNs846.K + 2 : ℕ) : ℝ) + 4)
    (2 * |C| * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (ArtinGaloisNs846.sc.n : ℝ) ^ 2 * (((ArtinGaloisNs846.K + 2 : ℕ) : ℝ) + 1) *
      Real.log R.q₀ * Real.exp (-(Real.log R.q₀ - Real.log ArtinGaloisNs846.x) / 10))
    ArtinGaloisNs846.D (R.r' * Real.log Q) (Real.log ArtinGaloisNs846.q) (3 * Real.log ArtinGaloisNs846.sc.lo) (Real.log Q) (Real.log ArtinGaloisNs846.x ^ 2)
    (∑ ν : Fin ArtinGaloisNs846.N, ∑ τ, ∫ u in (0 : ℝ)..Real.log ArtinGaloisNs846.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u))
    (∑ ν, (ArtinGaloisNs846.num ν : ℝ) ^ 2 * Real.exp (-((ArtinGaloisNs846.start ν : ℝ) * ArtinGaloisNs846.η))) (Real.sqrt ArtinGaloisNs846.x)
    (by simp) (Nat.cast_nonneg _) ha₀ (by exact_mod_cast Fintype.card_pos)
    (Real.sqrt_pos.mpr hxpos) (Real.log_natCast_nonneg Q)
    (Finset.sum_nonneg fun ν _ => by positivity) h_step_hyp_51080 hwt
    (fun b => by
      obtain ⟨h0, hn, hs, hst, hj⟩ := hF b
      exact core_arithmetic_prop_of_exp_card_lem (idealDiscrPrimeDef L) h_coeff_eq_hyp_48 K₀ C hCK h_step_hyp_23306 (Real.log_nonneg h_le_hyp_14506) h_step_hyp_45838 IsConvexMeasureExistsPred82 (ArtinGaloisNs846.CoreArithmeticNs2796 b)
        (IsWittSubspaceLtPred2 R.coreArithmeticDef_826 (Real.log R.q₀) ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 b)) h0 hn hs hst hj (convex_measure_le_lem_3752 hn) (convex_measure_eq_zero_lem_352 h0)
        (fun τ u hu => convex_measure_eq_zero_lem_818 h_step_hyp_23306 τ hu) (fun τ => convex_measure_exists_lem_140 h_step_hyp_23306 τ))
    (fun b => by
      obtain ⟨h0, hn, hs, hst, hj⟩ := hF b
      exact integral_prop_of_card_sum_lem h_step_hyp_23306 (Real.log_nonneg h_le_hyp_14506) h_step_hyp_45838.le h0 hn hs hst hj)
    (fun b => ArtinGaloisNs1402.card_ncard_le_lem_12 R _ _)
    (fun p _ b => by
      have h := SchemesCurvesNs564.card_sum_le_lem_128 (matrix_linear_exists_of_mvpoly_poly_lem_80 p b) ((R.q₀ : ℝ) ^ 2) (2 * Real.log R.q₀)
      have hsum : (∑ k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b}, R.S k.1) = R.artinGaloisDef_890 b := by
        funext τ u
        simp only [Finset.sum_apply]
        exact ArtinGaloisNs1402.artin_galois_eq_of_sum_lem_34 R h_le_hyp_14506 b τ u
      have hfb : (fun τ j => ∑ k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b}, (R.L' p).flat ArtinGaloisNs846.a₀ (R.S k.1) τ j) =
          R.sumDef_126 p.1 p.2 b := by
        funext τ j
        exact (Finset.sum_subtype (Finset.univ.filter fun k => R.absDef_362 k = b) (fun k => by simp)
          (fun k => (R.L' p).flat ArtinGaloisNs846.a₀ (R.S k) τ j)).symm
      rw [hsum, hfb] at h
      exact h)
    polynomial_rings_eq_lem_148 (R.log_le_lem_42 hlo) diff_on_diff_exists_lem_8 hce hfe hsq
  exact key

open Classical in
theorem ArtinGaloisNs692.log_sum_le_lem_164 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (hI : ArtinGaloisNs846.I = 0) (K₀ : ℕ)
    (C : ℝ) :
    ∑ b, IsLogPrimeSumLtPred2 (idealDiscrPrimeDef L) K₀ (Real.log ArtinGaloisNs846.x) (artinGaloisDef_1222 L ArtinGaloisNs846.η ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ArtinGaloisNs846.start ArtinGaloisNs846.ψ b) ≤
      ArtinGaloisNs846.D / (ArtinGaloisNs846.h * ArtinGaloisNs846.x) - Real.log ArtinGaloisNs846.q * ∑ b, sumIntegralDef_10 (Real.log ArtinGaloisNs846.x) (artinGaloisDef_1222 L ArtinGaloisNs846.η ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ArtinGaloisNs846.start ArtinGaloisNs846.ψ b) +
        ∑ b, (sumIntegralDef_10 (Real.log ArtinGaloisNs846.x) (artinGaloisDef_1222 L ArtinGaloisNs846.η ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ArtinGaloisNs846.start ArtinGaloisNs846.ψ b) *
            mass_2 (Real.log ArtinGaloisNs846.x) (artinGaloisDef_1222 L ArtinGaloisNs846.η ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ArtinGaloisNs846.start ArtinGaloisNs846.ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
          Real.log ArtinGaloisNs846.x ^ 2 * sumIntegralDef_10 (Real.log ArtinGaloisNs846.x) (artinGaloisDef_1222 L ArtinGaloisNs846.η ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ArtinGaloisNs846.start ArtinGaloisNs846.ψ b)) +
        C * ∑ ν, (ArtinGaloisNs846.num ν : ℝ) ^ 2 * Real.exp (-((ArtinGaloisNs846.start ν : ℝ) * ArtinGaloisNs846.η)) + ArtinGaloisNs846.I / Real.sqrt ArtinGaloisNs846.x := by
  have hN : ArtinGaloisNs846.N = 0 := by
    by_contra h
    have := (ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ⟨0, Nat.pos_of_ne_zero h⟩).isLt
    omega
  haveI : IsEmpty (Fin ArtinGaloisNs846.I) := by rw [hI]; infer_instance
  haveI : IsEmpty (Fin ArtinGaloisNs846.N) := by rw [hN]; infer_instance
  have hD := ArtinGaloisNs1402.convex_measure_eq_zero_lem_348 hN
  have hT : (1 : ℝ) ≤ ArtinGaloisNs846.sc.T := by linarith [ArtinGaloisNs846.sc.artin_galois_le_lem_1846]
  have hh : (1 : ℝ) ≤ ArtinGaloisNs846.h := le_trans (one_le_pow₀ hT) ArtinGaloisNs846.prime_val_lt_lem_2.prop_fld_1688
  have hx : 0 < ArtinGaloisNs846.x := by
    have h1 := ArtinGaloisNs846.sc.core_arithmetic_le_lem_838
    rw [ArtinGaloisNs846.prime_val_lt_lem_2.n_eq] at h1
    exact Nat.ceil_pos.mp h1
  simp only [Finset.univ_eq_empty, Finset.sum_empty, hI, Nat.cast_zero, zero_div, mul_zero, sub_zero,
    add_zero]
  exact div_nonneg hD (by positivity)

end ArtinDedekindLSeries
