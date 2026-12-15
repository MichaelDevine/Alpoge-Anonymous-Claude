module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois76
public import Proofs.ArtinGalois.ArtinGaloisNs2948ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs2948Add
public import Proofs.ArtinGalois.ArtinGaloisNs2948SumEqMatrix
public import Proofs.ArtinGalois.ArtinGaloisNs2948ConvexMeasureEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs254CombinatoricsGraphStruct34

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_2346 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs662, E.ArtinGaloisNs1166 F.m F.r (E.Z ^ k')⁻¹ (E.convex_measure_ne_zero_lem_166 F.v) →
      E.S.b F.B (E.S.nu_2 F.artinGaloisDef_1102) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.nu_2 F.polyMatrixProdDef) := by
  intro k
  obtain ⟨linear_recurrence_eq_lem_486, c1, h1⟩ := ArtinGaloisNs2948.coreArithmeticDef_620 hH (k + 2)
  obtain ⟨linear_recurrence_eq_lem_500, c2, h2⟩ := ArtinGaloisNs2948.add hH (k + 2)
  obtain ⟨linear_recurrence_eq_lem_320, matrix_linear_eq_lem_12938, h3⟩ := ArtinGaloisNs2948.convex_measure_eq_lem_4730 hH (k + 2)
  refine ⟨max linear_recurrence_eq_lem_486 (max linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320), max c1 (max c2 matrix_linear_eq_lem_12938), ?_⟩
  intro E hE F hF
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_step_hyp_632 : ∀ {m r : ℕ} {a : ConvexMeasureNs884 L} {δ δ' : ℝ}, δ ≤ δ' → E.ArtinGaloisNs1166 m r δ a → E.ArtinGaloisNs1166 m r δ' a := by
    intro m r a δ δ' hδ h q q' _ _ X X' e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308
    exact (h q q' X X' e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308).trans hδ
  have polynomial_rings_eventually_lem_74 : ∀ {a b : ℕ}, a ≤ b → (E.Z ^ b)⁻¹ ≤ (E.Z ^ a)⁻¹ := fun hab =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hab)
  obtain ⟨m, C, hC, hCf, h_mem_hyp_1704⟩ := Local2.CoreArithmeticNs3248.CombinatoricsGraphNs254.core_arithmetic_exists_lem_1018 F.X
  have e1 := h1 E (hE.mono (le_max_left _ _)) F (h_step_hyp_632 (polynomial_rings_eventually_lem_74 (le_max_left _ _)) hF)
  have e2 := h2 E (hE.mono (le_max_of_le_right (le_max_left _ _))) F
    (h_step_hyp_632 (polynomial_rings_eventually_lem_74 (le_max_of_le_right (le_max_left _ _))) hF) C hC hCf h_mem_hyp_1704
  have matrix_linear_eq_lem_9940 := h3 E (hE.mono (le_max_of_le_right (le_max_right _ _))) F
    (h_step_hyp_632 (polynomial_rings_eventually_lem_74 (le_max_of_le_right (le_max_right _ _))) hF)
  rw [ArtinGaloisNs2948.sum_eq_of_matrix_lem_2 F C hC hCf h_mem_hyp_1704] at e2
  have hk : 3 * (E.g.β * (E.Z ^ (k + 2))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hβ := E.g.val_fld_5168
    have e : (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * (E.Z ^ 2)⁻¹ := by
      rw [← mul_inv, ← pow_add]
    have h2' : 3 * (E.Z ^ 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      nlinarith
    have h_eq_hyp_8490 : 0 < E.g.β * (E.Z ^ k)⁻¹ := by positivity
    rw [e]
    calc 3 * (E.g.β * ((E.Z ^ k)⁻¹ * (E.Z ^ 2)⁻¹))
        = 3 * (E.Z ^ 2)⁻¹ * (E.g.β * (E.Z ^ k)⁻¹) := by ring
      _ ≤ 1 * (E.g.β * (E.Z ^ k)⁻¹) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ := one_mul _
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564

end
