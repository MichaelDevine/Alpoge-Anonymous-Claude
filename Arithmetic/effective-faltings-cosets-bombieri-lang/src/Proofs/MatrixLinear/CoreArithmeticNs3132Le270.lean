module
public import Proofs.AbelianHeights.CompleteVarietiesWittSubspaceNs188

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs3132
open AbcStatement NumberField Height Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs

variable {k : Type} [Field k] [NumberField k] {V : SchemesCurvesPointsNs k} {q s : ℕ}

theorem val_le_lem_270 (hFE : InjStruct16) (h_le_hyp_3118 : SchemesCurvesNs884) (hCF : SchemesCurvesStruct44)
    (𝒜 : V.MatrixLinearNs52 q s) (deriv_sum_eq_of_coeff_lem : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (diff_deriv_eq_lem_12 : ∀ a b, deriv_sum_eq_of_coeff_lem b (𝒜.τ a) = if a = b then 1 else 0) {K : V.SchemesCurvesNs8} {φ κ : V.K} {i : Fin (q + 1)}
    (hK : K.IsSchemesCurvesIffPred46 (φ • finrankSubmoduleMatrixDef 𝒜.τ)) (hκ : K.IsSchemesCurvesMemPred18 (𝒜.U i) κ) (hU : ∃ x, x ∈ (𝒜.U i).1)
    (O : ValuationSubring V.K) (hO : SchemesCurvesSchemeNs O (𝒜.t i)) :
    ∃ I : Fin V.dim → Fin s, 1 ≤ O.valuation (κ / φ * matrix_linear_eq_lem_128 (⇑deriv_sum_eq_of_coeff_lem) (𝒜.t i ∘ I)) := by
  obtain ⟨x, hx⟩ := hU
  have h_le_hyp_5262 : κ ≠ 0 := by
    intro h0
    exact (hκ x hx).1 (by simp [h0])
  have h_ne_zero_hyp_34 : φ ≠ 0 := by
    intro h0
    exact hK.1 (by simp [h0])
  obtain ⟨I, c, h_mem_hyp_2236, hc⟩ := hCF k V (𝒜.U i) s (𝒜.t i) K (φ • finrankSubmoduleMatrixDef 𝒜.τ) κ O ⟨x, hx⟩
    (𝒜.mvpolyPolyDef_1202 i) hK hκ hO
  obtain ⟨E, hE, -⟩ := hFE k V.K V.dim (h_le_hyp_3118 k V) deriv_sum_eq_of_coeff_lem
  have h_step_hyp_60436 : ∀ z : Fin V.dim → V.K, E (finrankSubmoduleMatrixDef z) = matrix_linear_eq_lem_128 (⇑deriv_sum_eq_of_coeff_lem) z := fun z => hE z
  have hτ : E (finrankSubmoduleMatrixDef 𝒜.τ) = 1 := by
    rw [h_step_hyp_60436]
    unfold matrix_linear_eq_lem_128
    have : (Matrix.of fun a b => deriv_sum_eq_of_coeff_lem b (𝒜.τ a)) = (1 : Matrix (Fin V.dim) (Fin V.dim) V.K) := by
      ext a b
      simp [diff_deriv_eq_lem_12, Matrix.one_apply]
    rw [this, Matrix.det_one]
  have key : κ⁻¹ * φ = c * matrix_linear_eq_lem_128 (⇑deriv_sum_eq_of_coeff_lem) (𝒜.t i ∘ I) := by
    have := congrArg E hc
    rw [map_smul, map_smul, map_smul, hτ, h_step_hyp_60436] at this
    simpa [smul_eq_mul, mul_assoc] using this
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp [h_le_hyp_5262, h_ne_zero_hyp_34] at key
  refine ⟨I, ?_⟩
  have zmodDef_48 : κ / φ * matrix_linear_eq_lem_128 (⇑deriv_sum_eq_of_coeff_lem) (𝒜.t i ∘ I) = c⁻¹ := by
    have hj : matrix_linear_eq_lem_128 (⇑deriv_sum_eq_of_coeff_lem) (𝒜.t i ∘ I) = κ⁻¹ * φ / c := by
      rw [key]; field_simp
    rw [hj]; field_simp
  rw [zmodDef_48]
  have hle : O.valuation c ≤ 1 := (O.valuation_le_one_iff c).2 h_mem_hyp_2236
  calc (1 : _) = O.valuation (c * c⁻¹) := by rw [mul_inv_cancel₀ hc0, map_one]
    _ = O.valuation c * O.valuation c⁻¹ := map_mul _ _ _
    _ ≤ O.valuation c⁻¹ := mul_le_of_le_one_left' hle

end Arithmetic2.CompleteVarieties.CoreArithmeticNs3132
