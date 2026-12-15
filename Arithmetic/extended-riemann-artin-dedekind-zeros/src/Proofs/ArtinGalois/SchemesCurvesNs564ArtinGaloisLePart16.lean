module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart110
public import Proofs.ArtinGalois.SchemesCurvesNs564Star
public import Proofs.ArtinGalois.SchemesCurvesNs564IdealNormIdeal
public import Proofs.CoreArithmetic.CoreArithmeticNs2344AbsLe872
public import Proofs.ArtinGalois.SchemesCurvesNs564MvpolyPoly18
public import Proofs.ArtinGalois.ArtinGaloisNs616ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs616SumNeZero
public import Proofs.ArtinGalois.ArtinGaloisNs616CoreArithmeticEq
public import Proofs.ArtinGalois.ArtinGaloisNs616IdealExists
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_550 {R : Type*} [MetricSpace R] [CoreArithmeticNs3666 R] [CoreArithmeticNs176 R] (a b c yb ub h_step_hyp_33942 : R) (θ PolynomialRingsNs1074 e : ℝ)
    (hip : tensorLiouvilleDef_126 a b = tensorLiouvilleDef_126 yb ub) (hdy : dist a yb ≤ θ) (hdu : dist b c ≤ θ) (hst : tensorLiouvilleDef_126 yb c ≤ tensorLiouvilleDef_126 yb h_step_hyp_33942 + θ)
    (hnb : norm_integral_eq_of_measurable_lem b ≤ PolynomialRingsNs1074) (hny : norm_integral_eq_of_measurable_lem yb ≤ PolynomialRingsNs1074) (he : θ + PolynomialRingsNs1074 * θ + PolynomialRingsNs1074 * θ ≤ e) : tensorLiouvilleDef_126 yb ub ≤ tensorLiouvilleDef_126 yb h_step_hyp_33942 + e := by
  have f1 := CoreArithmeticNs3666.abs_le_lem_896 b a yb
  have f2 := CoreArithmeticNs3666.abs_le_lem_896 yb b c
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 a b] at hip
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 b yb] at f1
  have g1 : norm_integral_eq_of_measurable_lem b * dist a yb ≤ PolynomialRingsNs1074 * θ := mul_le_mul hnb hdy dist_nonneg (le_trans (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 b) hnb)
  have g2 : norm_integral_eq_of_measurable_lem yb * dist b c ≤ PolynomialRingsNs1074 * θ := mul_le_mul hny hdu dist_nonneg (le_trans (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 yb) hny)
  have h1 := (abs_le.1 f1).2
  have h2 := (abs_le.1 f2).2
  linarith

theorem artin_galois_le_lem_1388 {Z : ℝ} (IsConvexMeasureExistsPred82 : 2 ≤ Z) (k κ : ℕ) :
    (Z ^ (k + κ + 6))⁻¹ + Z ^ (κ + 4) * (Z ^ (k + κ + 6))⁻¹ + Z ^ (κ + 4) * (Z ^ (k + κ + 6))⁻¹ ≤ (Z ^ k)⁻¹ := by
  have h_diff_hyp : 0 < Z := by linarith
  have hb : 1 ≤ Z ^ (κ + 4) := one_le_pow₀ (by linarith)
  have h_le_hyp_11694 : 4 ≤ Z ^ 2 := by nlinarith
  have deriv_coeff_nat_deg_le_lem_6 : Z ^ (k + κ + 6) = Z ^ k * (Z ^ (κ + 4) * Z ^ 2) := by ring
  have hk : 0 < Z ^ k := pow_pos h_diff_hyp k
  have hD : 0 < Z ^ k * (Z ^ (κ + 4) * Z ^ 2) := by positivity
  calc (Z ^ (k + κ + 6))⁻¹ + Z ^ (κ + 4) * (Z ^ (k + κ + 6))⁻¹ + Z ^ (κ + 4) * (Z ^ (k + κ + 6))⁻¹
        = (1 + 2 * Z ^ (κ + 4)) / (Z ^ k * (Z ^ (κ + 4) * Z ^ 2)) := by rw [deriv_coeff_nat_deg_le_lem_6]; ring
    _ ≤ (Z ^ (κ + 4) * Z ^ 2) / (Z ^ k * (Z ^ (κ + 4) * Z ^ 2)) := by
        gcongr
        nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_11694 (le_trans zero_le_one hb)]
    _ = (Z ^ k)⁻¹ := by
        have : Z ^ (κ + 4) * Z ^ 2 ≠ 0 := by positivity
        field_simp

open Classical in
theorem card_le_lem_732 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → ArtinGaloisNs950 L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.CoreArithmeticNs114 m r₁ F → E.CoreArithmeticNs114 m r₂ F' → E.IsArtinGaloisNeZeroPred16 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.SchemesCurvesNs40 m (r₁ + r₂) Q →
      E.SchemesCurvesNs40 m (r₁ + r₂) (Q * E.Υ ^ 2) → E.SchemesCurvesNs40 m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, ConvexMeasureNs1540 E.w E.sc m (q z)) → E.IsArtinGaloisPropPred54 X → j₁ < E.CoreArithmeticNs2718 → j₂ < E.CoreArithmeticNs2718 →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
      E.artinGaloisDef_130 F F' t q X ≤
        E.artinGaloisDef_130 F F' (Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) q X + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨mvpoly_poly_coeff_le_lem_92, hC⟩ := artin_galois_eq_zero_lem_472 (L := L)
  obtain ⟨matrixDef_390, hM⟩ := ArtinGaloisNs616.core_arithmetic_exists_lem_1016 hH κ
  obtain ⟨cN, hN⟩ := ArtinGaloisNs616.sum_ne_zero_of_abs_lem hH κ (k + κ + 6)
  obtain ⟨artinGaloisDef_92, hB⟩ := ArtinGaloisNs616.core_arithmetic_eq_lem_8050 hH κ
  obtain ⟨cS, hS⟩ := ArtinGaloisNs616.ideal_exists_lem hH κ (k + κ + 6)
  refine ⟨mvpoly_poly_coeff_le_lem_92 + matrixDef_390 + cN + artinGaloisDef_92 + cS, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 h_mem_hyp_2948 hmn hr hF hF' h_mem_hyp_672 hxy htx h_step_hyp_46168 hle hQ hS1
    hS2 val_fld_1558 h_ideal_hyp_46 hqz h_step_hyp_14174 matrix_eq_zero_lem_168 hj₁ hj₂ hFi h_le_hyp_7938 det_exists_lem_30
  have h_step_hyp_2238 : ∀ c' : ℕ, c' ≤ mvpoly_poly_coeff_le_lem_92 + matrixDef_390 + cN + artinGaloisDef_92 + cS → E.ConvexMeasureSitesNs2 c' := fun _ h => hE.mono h
  have hZ2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  obtain ⟨v, abs_sum_le_lem_246, hv1, h_step_hyp_46954⟩ := hC E (h_step_hyp_2238 mvpoly_poly_coeff_le_lem_92 (by omega)) τ τ' det_exists_lem_30
  obtain ⟨-, h_cont_hyp_126⟩ := hM E (h_step_hyp_2238 matrixDef_390 (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_mem_hyp_2948 hmn hr hF hF'
    h_mem_hyp_672 hxy htx h_step_hyp_46168 hle hQ hS1 hS2 val_fld_1558 h_ideal_hyp_46 hqz h_step_hyp_14174 matrix_eq_zero_lem_168 hj₁ hj₂ hFi h_le_hyp_7938 det_exists_lem_30
  obtain ⟨hdy, hdu⟩ := hN E (h_step_hyp_2238 cN (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_mem_hyp_2948 hmn hr hF hF'
    h_mem_hyp_672 hxy htx h_step_hyp_46168 hle hQ hS1 hS2 val_fld_1558 h_ideal_hyp_46 hqz h_step_hyp_14174 matrix_eq_zero_lem_168 hj₁ hj₂ hFi h_le_hyp_7938 det_exists_lem_30 v abs_sum_le_lem_246 hv1 h_step_hyp_46954
  obtain ⟨hny, h_eq_hyp_2426⟩ := hB E (h_step_hyp_2238 artinGaloisDef_92 (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_mem_hyp_2948 hmn hr hF hF'
    h_mem_hyp_672 hxy htx h_step_hyp_46168 hle hQ hS1 hS2 val_fld_1558 h_ideal_hyp_46 hqz h_step_hyp_14174 matrix_eq_zero_lem_168 hj₁ hj₂ hFi h_le_hyp_7938 det_exists_lem_30
  have hst := hS E (h_step_hyp_2238 cS (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_mem_hyp_2948 hmn hr hF hF'
    h_mem_hyp_672 hxy htx h_step_hyp_46168 hle hQ hS1 hS2 val_fld_1558 h_ideal_hyp_46 hqz h_step_hyp_14174 matrix_eq_zero_lem_168 hj₁ hj₂ hFi h_le_hyp_7938 det_exists_lem_30
  obtain ⟨-, hn2, hip⟩ := h_cont_hyp_126 v
  have h_step_hyp_16092 : (0 : ℝ) ≤ E.Z ^ (κ + 4) := by positivity
  have hsq : E.Z ^ (2 * κ + 8) = (E.Z ^ (κ + 4)) ^ 2 := by ring
  rw [hsq] at hny h_eq_hyp_2426
  have h_step_hyp_10584 := (pow_le_pow_iff_left₀ (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) h_step_hyp_16092 two_ne_zero).1 hny
  have h_step_hyp_30832 := (pow_le_pow_iff_left₀ (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) h_step_hyp_16092 two_ne_zero).1 h_eq_hyp_2426
  have h1 : (fun z => E.IsSubmoduleIffPred (F ((Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) z).1)) =
      fun z => E.IsSubmoduleIffPred (F (t z).1) := by
    funext z
    by_cases hzy : z = y
    · subst hzy; simp [h_step_hyp_46168]
    · rw [Function.update_of_ne hzy]
      by_cases hzx : z = x
      · subst hzx; simp [htx]
      · rw [Function.update_of_ne hzx]
  have h2 : (fun z => E.IsSubmoduleIffPred (F' ((Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) z).2)) =
      IsArtinGaloisExistsPred22 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) x y := by
    funext z
    simp only [IsArtinGaloisExistsPred22]
    by_cases hzx : z = x
    · subst hzx; simp [Function.update_apply, hxy, h_step_hyp_46168]
    · by_cases hzy : z = y
      · subst hzy; simp [Function.update_apply, hzx, htx]
      · simp [Function.update_apply, hzx, hzy]
  have hR : E.artinGaloisDef_130 F F' (Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) q X =
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X))
        (E.S.zmodZmodDef (E.artinGaloisDef_332 (IsArtinGaloisExistsPred22 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) x y) q X)) := by
    unfold artinGaloisDef_130
    rw [h1, h2]
  rw [hR]
  exact artin_galois_le_lem_550 _ _ _ _ _ _ _ _ _ hip hdy hdu hst (hn2.trans_le h_step_hyp_30832) h_step_hyp_10584 (artin_galois_le_lem_1388 hZ2 k κ)

end ArtinDedekindLSeries.SchemesCurvesNs564

end
