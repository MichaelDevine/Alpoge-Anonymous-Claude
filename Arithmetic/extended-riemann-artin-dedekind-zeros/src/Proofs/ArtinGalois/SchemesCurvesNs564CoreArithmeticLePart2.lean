module
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisNe
public import Proofs.ArtinGalois.ArtinGaloisNs3106ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs3106ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs3106MatrixLinearEq
public import Proofs.ArtinGalois.ArtinGaloisNs3106Norm

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ArtinGaloisNs3106.core_arithmetic_le_lem_4212 (E : SchemesCurvesNs564 L) (k κ' : ℕ) :
    (E.Z ^ (k + 1))⁻¹ + E.Z ^ κ' * (E.Z ^ (k + κ' + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have h1 : E.Z ^ κ' * (E.Z ^ (k + κ' + 1))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [show k + κ' + 1 = κ' + (k + 1) by omega, pow_add, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_pos h_diff_hyp κ').ne', one_mul]
  have h2 : (E.Z ^ (k + 1))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by rw [pow_succ, mul_inv]
  have h3 : E.Z⁻¹ ≤ 1 / 100 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) IsConvexMeasureExistsPred82
  have he : 0 < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos h_diff_hyp k)
  rw [h1, h2]
  nlinarith

theorem artin_galois_le_lem_1714 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ (a₀ a₁ : ConvexMeasureNs884 L) (w : Fin F.M → ℝ≥0), ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m a₀ → ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m a₁ →
      (∀ τ j μ, a₀ τ j μ ≤ F.s τ j μ) → (∀ τ j μ, a₁ τ j μ ≤ F.s τ j μ) → w ≤ 1 →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 a₀ F.q F.X ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ fun k => E.ℛ.matrix_linear_exists_lem_470 a₁ F.q₁ (F.CombinatoricsGraphNs270 k)))
        (E.S.zmodZmodDef (F.CoreArithmeticNs1612 w)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨convexMeasureDef_830, hT⟩ := ArtinGaloisNs3106.top (L := L)
  obtain ⟨cN, hN⟩ := ArtinGaloisNs3106.norm (L := L) κ
  obtain ⟨h_mem_hyp_3274, hO⟩ := ArtinGaloisNs3106.matrix_linear_eq_zero_lem_1342 hH κ (k + 1)
  obtain ⟨cont_deriv_norm_eq_lem_4, hD⟩ := ArtinGaloisNs3106.sum_ne_zero_of_abs_lem hH κ (k + (κ + 3) + 1)
  refine ⟨convexMeasureDef_830 + cN + h_mem_hyp_3274 + cont_deriv_norm_eq_lem_4, fun E hE F hM a₀ a₁ w ha₀ ha₁ hs₀ hs₁ hw => ?_⟩
  have h_step_hyp_2238 : ∀ c', c' ≤ convexMeasureDef_830 + cN + h_mem_hyp_3274 + cont_deriv_norm_eq_lem_4 → E.ConvexMeasureSitesNs2 c' := fun _ h => hE.mono h
  obtain ⟨W, h_le_hyp_8298, h_eq_hyp_6030, h_step_hyp_34328⟩ := hT E (h_step_hyp_2238 convexMeasureDef_830 (by omega)) F
  have h1 := hO E (h_step_hyp_2238 h_mem_hyp_3274 (by omega)) F hM W h_le_hyp_8298 h_eq_hyp_6030 a₀ a₁ w ha₀ ha₁ hs₀ hs₁ hw
  have h2 := hD E (h_step_hyp_2238 cont_deriv_norm_eq_lem_4 (by omega)) F hM W h_le_hyp_8298 h_step_hyp_34328 w hw
  have h3 := hN E (h_step_hyp_2238 cN (by omega)) F hM a₀ a₁ ha₀ ha₁ hs₀ hs₁
  have h4 := (abs_le.1 (CoreArithmeticNs3666.abs_le_lem_896
    (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 a₀ F.q F.X ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ fun k => E.ℛ.matrix_linear_exists_lem_470 a₁ F.q₁ (F.CombinatoricsGraphNs270 k)))
    (E.S.zmodZmodDef (F.CoreArithmeticNs1612 w))
    (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun i : Option (Fin F.M) => i.elim 0 fun j => w j • F.c) (fun _ => E.top) W)))).2
  have h5 := mul_le_mul h3 h2 dist_nonneg (pow_nonneg (le_trans (by norm_num) E.prop_fld_1142) _)
  have core_arithmetic_eq_lem_23628 := ArtinGaloisNs3106.core_arithmetic_le_lem_4212 E k (κ + 3)
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564

end
