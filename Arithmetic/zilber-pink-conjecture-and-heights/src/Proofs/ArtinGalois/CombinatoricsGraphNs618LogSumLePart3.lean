module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.CoreArithmetic.FieldMatrixMatrixLt
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CutArtinGaloisEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumLe920
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville
namespace ArtinGaloisNs1650
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem log_sum_le_lem : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.ArtinGaloisNs1830 k),
    -∑ v, h.height_2 (E.z v) - c * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * (E.PolynomialRingsNs1248 + 1)) ≤ h.sumDef_304 (E.polynomialRingsDef_1168 (2 * E.PolynomialRingsNs1248)) := by
  obtain ⟨artinGaloisDef_1328, prop_fld_2202, hnorm⟩ := ArtinGaloisNs850.matrix_le_lem_20 h
  set K0 : ℝ := 2 * Real.log artinGaloisDef_1328 + 18 * Real.log 12 + 18 * Real.log (Fintype.card h.D) with hK0
  have h_log_le_hyp_848 : 0 ≤ Real.log artinGaloisDef_1328 := Real.log_nonneg prop_fld_2202
  have h_log_abs_le_hyp_14 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have h_log_le_hyp_116 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  have h_le_hyp_900 : 0 ≤ K0 := by rw [hK0]; linarith
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 ≤ K0 / Real.log 2 := div_nonneg h_le_hyp_900 polynomial_rings_mem_of_mvpoly_poly_lem_170.le
  refine ⟨K0 / Real.log 2 + 22, by linarith, fun {k} E => ?_⟩
  set X : ℝ := Real.log (2 * E.H * (E.PolynomialRingsNs1248 + 1)) with hX
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hr0 : (0 : ℝ) ≤ E.PolynomialRingsNs1248 := Nat.cast_nonneg _
  have hpos : 0 < 2 * (E.H : ℝ) * (E.PolynomialRingsNs1248 + 1) := by positivity
  have hX2 : Real.log 2 ≤ X := Real.log_le_log (by norm_num) (by nlinarith)
  have h_step_hyp_61424 : 0 ≤ X := le_trans polynomial_rings_mem_of_mvpoly_poly_lem_170.le hX2
  obtain ⟨h_le_hyp_5712, h_step_hyp_22810⟩ := ArtinGaloisNs2636.sum_le_lem_920 h E
  have h_step_hyp_45180 : E.polynomialRingsDef_1168 (2 * E.PolynomialRingsNs1248) = (CoreArithmeticFieldNs48.lam E.z E.R).tensorLiouvilleDef_10 (toF (IsMatrixMatrixLtPred2 E.submoduleZmodDef_2 E.R (2 * E.PolynomialRingsNs1248))) :=
    core_arithmetic_eq_of_matrix_det_lem_38 (algebraMap (𝓞 L) L) E.toData2 E.submoduleZmodDef_2 (fun v => E.cast v) E.one (2 * E.PolynomialRingsNs1248)
  have h_step_hyp_7268 : ∀ i j, NumberField.house ((IsMatrixMatrixLtPred2 E.submoduleZmodDef_2 E.R (2 * E.PolynomialRingsNs1248) i j : 𝓞 L) : L) ≤
      (2 * (E.H : ℝ)) ^ (2 * E.PolynomialRingsNs1248 - 1) :=
    fun i j => core_arithmetic_le_of_matrix_lem_70 E.submoduleZmodDef_2 (H := (E.H : ℝ)) (fun v i j => E.bound v i j) E.R (2 * E.PolynomialRingsNs1248) i j
  have hN1 : (1 : ℝ) ≤ artinGaloisDef_1328 * (2 * (E.H : ℝ)) ^ (2 * E.PolynomialRingsNs1248 - 1) := by
    have : (1 : ℝ) ≤ (2 * (E.H : ℝ)) ^ (2 * E.PolynomialRingsNs1248 - 1) := one_le_pow₀ (by linarith)
    nlinarith
  have hcomap := Ext.log_card_le_of_matrix_lem_2 h.toExt (CoreArithmeticFieldNs48.lam E.z E.R) h_le_hyp_5712 (IsMatrixMatrixLtPred2 E.submoduleZmodDef_2 E.R (2 * E.PolynomialRingsNs1248)) hN1
    (hnorm (IsMatrixMatrixLtPred2 E.submoduleZmodDef_2 E.R (2 * E.PolynomialRingsNs1248)) _ h_step_hyp_7268)
  have hcard : Fintype.card (CoreArithmeticFieldNs48.ConvexMeasureNs1754 E.R) = 2 * E.PolynomialRingsNs1248 := CoreArithmeticFieldNs48.matrix_card_sum_eq_lem _
  rw [hcard, Fintype.card_fin] at hcomap
  push_cast at hcomap
  rw [h_step_hyp_45180]
  have h_log_le_hyp_632 : Real.log (artinGaloisDef_1328 * (2 * (E.H : ℝ)) ^ (2 * E.PolynomialRingsNs1248 - 1)) ≤ Real.log artinGaloisDef_1328 + 2 * (E.PolynomialRingsNs1248 : ℝ) * X := by
    have h_le_hyp_338 : 0 < 2 * (E.H : ℝ) := by linarith
    rw [Real.log_mul (by linarith) (pow_ne_zero _ h_le_hyp_338.ne'), Real.log_pow]
    have hl : Real.log (2 * (E.H : ℝ)) ≤ X := Real.log_le_log h_le_hyp_338 (by nlinarith)
    have h_ne_zero_hyp_608 : 0 ≤ Real.log (2 * (E.H : ℝ)) := Real.log_nonneg (by linarith)
    have hc : ((2 * E.PolynomialRingsNs1248 - 1 : ℕ) : ℝ) ≤ 2 * (E.PolynomialRingsNs1248 : ℝ) := by
      have : 2 * E.PolynomialRingsNs1248 - 1 ≤ 2 * E.PolynomialRingsNs1248 := Nat.sub_le _ _
      exact_mod_cast this
    have hc0 : (0 : ℝ) ≤ ((2 * E.PolynomialRingsNs1248 - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have ideal_iff_lem_88 : coreArithmeticDef_2634 (2 * E.PolynomialRingsNs1248 + 2 * (2 * E.PolynomialRingsNs1248)) ≤ 6 * (E.PolynomialRingsNs1248 : ℝ) * (Real.log 12 + X) := by
    unfold coreArithmeticDef_2634
    have he : ((2 * E.PolynomialRingsNs1248 + 2 * (2 * E.PolynomialRingsNs1248) : ℕ) : ℝ) = 6 * (E.PolynomialRingsNs1248 : ℝ) := by push_cast; ring
    rw [he]
    rcases Nat.eq_zero_or_pos E.PolynomialRingsNs1248 with h0 | h0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ E.PolynomialRingsNs1248 := by exact_mod_cast h0
      have hle : Real.log (2 * (6 * (E.PolynomialRingsNs1248 : ℝ))) ≤ Real.log 12 + X := by
        rw [hX, ← Real.log_mul (by norm_num) hpos.ne']
        exact Real.log_le_log (by positivity) (by nlinarith)
      exact mul_le_mul_of_nonneg_left      hle (by positivity)
  have PolynomialRingsNs1186 : 2 * (E.PolynomialRingsNs1248 : ℝ) * Real.log (artinGaloisDef_1328 * (2 * (E.H : ℝ)) ^ (2 * E.PolynomialRingsNs1248 - 1)) ≤
      2 * (E.PolynomialRingsNs1248 : ℝ) * (Real.log artinGaloisDef_1328 + 2 * (E.PolynomialRingsNs1248 : ℝ) * X) :=
    mul_le_mul_of_nonneg_left h_log_le_hyp_632 (by positivity)
  have PolynomialRingsNs2176 : (E.PolynomialRingsNs1248 : ℝ) ≤ (E.PolynomialRingsNs1248 : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos E.PolynomialRingsNs1248 with h0 | h0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ E.PolynomialRingsNs1248 := by exact_mod_cast h0
      nlinarith
  have MatrixLinearNs1284 : K0 ≤ K0 / Real.log 2 * X := by
    have := mul_le_mul_of_nonneg_left hX2 hq
    rwa [div_mul_cancel₀ _ polynomial_rings_mem_of_mvpoly_poly_lem_170.ne'] at this
  have CoreArithmeticNs3954 : (E.PolynomialRingsNs1248 : ℝ) * K0 ≤ (E.PolynomialRingsNs1248 : ℝ) ^ 2 * (K0 / Real.log 2 * X) :=
    le_trans (mul_le_mul_of_nonneg_right PolynomialRingsNs2176 h_le_hyp_900) (mul_le_mul_of_nonneg_left MatrixLinearNs1284 (by positivity))
  have G2 : (E.PolynomialRingsNs1248 : ℝ) * X ≤ (E.PolynomialRingsNs1248 : ℝ) ^ 2 * X := mul_le_mul_of_nonneg_right PolynomialRingsNs2176 h_step_hyp_61424
  have ArtinGaloisNs2546 : (E.PolynomialRingsNs1248 : ℝ) * Real.log 12 * 18 + (E.PolynomialRingsNs1248 : ℝ) * Real.log (Fintype.card h.D) * 18 +
      (E.PolynomialRingsNs1248 : ℝ) * Real.log artinGaloisDef_1328 * 2 = (E.PolynomialRingsNs1248 : ℝ) * K0 := by rw [hK0]; ring
  nlinarith [PolynomialRingsNs1186, ideal_iff_lem_88, CoreArithmeticNs3954, G2, ArtinGaloisNs2546, h_step_hyp_22810, hcomap]

end ArtinGaloisNs1650
end AnalyticZeroFree.Field
