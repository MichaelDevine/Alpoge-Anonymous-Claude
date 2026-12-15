module
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisNe
public import Proofs.ArtinGalois.ArtinGaloisNs572ArtinGaloisLe
public import Proofs.ConvexMeasure.ConvexMeasureNs772ArtinGaloisLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3106
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem norm : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ (a₀ a₁ : ConvexMeasureNs884 L), ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m a₀ → ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m a₁ →
      (∀ τ j μ, a₀ τ j μ ≤ F.s τ j μ) → (∀ τ j μ, a₁ τ j μ ≤ F.s τ j μ) →
      norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 a₀ F.q F.X ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ fun k => E.ℛ.matrix_linear_exists_lem_470 a₁ F.q₁ (F.CombinatoricsGraphNs270 k))) ≤
        E.Z ^ (κ + 3) := by
  intro κ
  obtain ⟨c₁, h₁⟩ := ArtinGaloisNs720.artin_galois_le_lem_3040 (L := L)
  obtain ⟨c₂, h₂⟩ := ArtinGaloisNs720.artin_galois_le_lem_3208 (L := L)
  obtain ⟨c₃, h₃⟩ := artin_galois_le_lem_2484 (L := L)
  refine ⟨c₁ + c₂ + c₃, fun E hE F hM a₀ a₁ ha₀ ha₁ _ _ => ?_⟩
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have hT : (E.sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [E.sc.artin_galois_le_lem_1846])
  have hi : ∀ (a : ConvexMeasureNs884 L) (q : ℕ) [NeZero q] (X : towerBound → convexMeasureDef_696 E.w.D q), E.ArtinGaloisNs1154 F.m a q → MatrixLinearNs1134 X →
      norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a q X) ≤ 2 * E.Z ^ 2 := by
    intro a q _ X ha hX
    rw [← ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 E.S]
    have hsq := h₁ E (hE.mono (by omega)) F.m q a X ha hX
    have hg := h₂ E (hE.mono (by omega)) F.m a ha.2.2.2.1 ha.2.2.1
    have h0 := convex_measure_eq_zero_lem_728 (E.core_arithmetic_le_lem_14 a q X)
    have h_step_hyp_1252 : E.Z ^ 3 + 1 ≤ (2 * E.Z ^ 2) ^ 2 := by nlinarith
    nlinarith
  have h_eq_hyp_5914 := (h₃ E (hE.mono (by omega)) F).1 F.y (by simp) F.q₁ (by simp)
  have hU := artin_galois_prop_lem_638 F
  have hx := hi a₀ F.q F.X ⟨F.prop_fld_1336, F.m_le_n, F.prop_fld_72, ha₀, F.adm⟩ hU.1
  have hk : ∀ k, norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a₁ F.q₁ (F.CombinatoricsGraphNs270 k)) ≤ 2 * E.Z ^ 2 := fun k =>
    hi a₁ F.q₁ (F.CombinatoricsGraphNs270 k) ⟨F.prop_fld_1336, F.m_le_n, F.prop_fld_72, ha₁, h_eq_hyp_5914.2.2.2.2⟩
      (ConvexMeasureNs772.artin_galois_prop_lem_1626 E hU.2.1 k)
  rw [ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 E.S]
  have h1 := AnalyticZeroFree.CombinatoricsGraphNs230.combinatorics_graph_le_lem_520 (E.ℛ.matrix_linear_exists_lem_470 a₀ F.q F.X) (core_arithmetic_prop_lem_1546 Finset.univ fun k => E.ℛ.matrix_linear_exists_lem_470 a₁ F.q₁ (F.CombinatoricsGraphNs270 k))
  have h2 := (ArtinGaloisNs572.sum_le_lem_1362 Finset.univ fun k => E.ℛ.matrix_linear_exists_lem_470 a₁ F.q₁ (F.CombinatoricsGraphNs270 k)).trans
    (Finset.sum_le_card_nsmul _ _ _ fun k _ => hk k)
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at h2
  have h_lt_hyp_1880 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  have hQ : (0 : ℝ) ≤ E.Z ^ 2 := by positivity
  have e1 : (F.M : ℝ) * (2 * E.Z ^ 2) ≤ E.Z ^ κ * (2 * E.Z ^ 2) :=
    mul_le_mul_of_nonneg_right hM (by positivity)
  have e2 : 2 * E.Z ^ 2 ≤ E.Z ^ κ * (2 * E.Z ^ 2) := le_mul_of_one_le_left (by positivity) h_lt_hyp_1880
  have matrix_linear_eq_lem_9940 : E.Z ^ κ * (4 * E.Z ^ 2) ≤ E.Z ^ κ * E.Z ^ 2 * E.Z := by
    have : 0 ≤ E.Z ^ κ * E.Z ^ 2 := by positivity
    nlinarith
  have matrix_linear_eq_lem_662 : E.Z ^ (κ + 3) = E.Z ^ κ * E.Z ^ 2 * E.Z := by ring
  rw [matrix_linear_eq_lem_662]
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3106

end
