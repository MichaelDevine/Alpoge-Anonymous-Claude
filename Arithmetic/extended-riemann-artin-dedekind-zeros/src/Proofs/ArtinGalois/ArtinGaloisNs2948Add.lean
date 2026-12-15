module
public import Proofs.ArtinGalois.ArtinGaloisNs2948ArtinGalois568
public import Proofs.ArtinGalois.ArtinGaloisNs2912ArtinGaloisLePart3
public import Proofs.ArtinGalois.ArtinGaloisNs2912ArtinGaloisLePart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem add (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs662, E.ArtinGaloisNs1166 F.m F.r (E.Z ^ k')⁻¹ (E.convex_measure_ne_zero_lem_166 F.v) →
      ∀ {m : ℕ} (C : towerBound → Fin m), MatrixLinearNs1134 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      IsConvexMeasureEqPred184 C (fun ω => (F.X.V ω, F.X.A ω)) →
      IsConvexMeasureEqPred184 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      E.S.b F.B (E.S.nu_2 (artinGaloisDef_568 F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.nu_2 (artinGaloisDef_568 F ⊞₂ artinGaloisDef_1460 F C)) := by
  intro k
  obtain ⟨linear_recurrence_eq_lem_486, c1, h1⟩ := ArtinGaloisNs2912.artin_galois_le_lem_3658 hH (k + 1)
  obtain ⟨linear_recurrence_eq_lem_500, c2, h2⟩ := ArtinGaloisNs2912.artin_galois_le_lem_3672 hH (k + 1)
  refine ⟨max linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500, max c1 c2, ?_⟩
  intro E hE F hF m C hC hCf h_mem_hyp_1704
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_step_hyp_632 : ∀ {m r : ℕ} {a : ConvexMeasureNs884 L} {δ δ' : ℝ}, δ ≤ δ' → E.ArtinGaloisNs1166 m r δ a → E.ArtinGaloisNs1166 m r δ' a := by
    intro m r a δ δ' hδ h q q' _ _ X X' e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308
    exact (h q q' X X' e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308).trans hδ
  have polynomial_rings_eventually_lem_74 : ∀ {a b : ℕ}, a ≤ b → (E.Z ^ b)⁻¹ ≤ (E.Z ^ a)⁻¹ := fun hab =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hab)
  have e1 := h1 E (hE.mono (le_max_left _ _)) F (h_step_hyp_632 (polynomial_rings_eventually_lem_74 (le_max_left _ _)) hF) C hC hCf h_mem_hyp_1704
  have e2 := h2 E (hE.mono (le_max_right _ _)) F (h_step_hyp_632 (polynomial_rings_eventually_lem_74 (le_max_right _ _)) hF) C hC hCf h_mem_hyp_1704
  have hk : 2 * (E.g.β * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hβ := E.g.val_fld_5168
    have e : (E.Z ^ (k + 1))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by
      rw [← mul_inv, ← pow_succ]
    have h2' : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    have h_eq_hyp_8490 : 0 < E.g.β * (E.Z ^ k)⁻¹ := by positivity
    rw [e]
    calc 2 * (E.g.β * ((E.Z ^ k)⁻¹ * E.Z⁻¹))
        = 2 * E.Z⁻¹ * (E.g.β * (E.Z ^ k)⁻¹) := by ring
      _ ≤ 1 * (E.g.β * (E.Z ^ k)⁻¹) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ := one_mul _
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948

end
