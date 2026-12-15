module

public import Proofs.ArtinGalois.ArtinGaloisNs1414ArtinGalois458
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisNe
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLt

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414.ArtinGaloisNs2084
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.SchemesCurvesNs564

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_mem_lem_1066 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ → ∀ X₀ : towerBound → convexMeasureDef_696 E.w.D F.q,
      MatrixLinearNs1134 (fun ω => (X₀ ω, fun k => F.CombinatoricsGraphNs270 k ω)) →
      (E.ℛ.matrix_linear_exists_lem_470 F.y F.q X₀, E.ℛ.matrix_linear_exists_lem_470 F.deriv_coeff_abs_mem_lem F.q X₀) ∈ artinGaloisDef_328 E.ℛ E.g ∧
        CoreArithmeticNs1634 E.w.toExt {E.ℛ.matrix_linear_exists_lem_470 F.y F.q X₀, E.ℛ.matrix_linear_exists_lem_470 F.deriv_coeff_abs_mem_lem F.q X₀} {F.artinGaloisDef_1116, artinGaloisDef_458 F} := by
  intro κ
  obtain ⟨c2, h2⟩ := ArtinGaloisNs2074.artin_galois_le_lem_528 (L := L)
  obtain ⟨matrix_linear_eq_lem_12938, h3⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.artin_galois_le_lem_2484 (L := L)
  refine ⟨max c2 matrix_linear_eq_lem_12938, fun E hE F _ X₀ hU => ?_⟩
  have val_fld_1674 : E.ConvexMeasureSitesNs2 c2 := hE.mono (le_max_left _ _)
  have val_fld_2138 : E.ConvexMeasureSitesNs2 matrix_linear_eq_lem_12938 := hE.mono (le_max_right _ _)
  have h_norm_lt_hyp_2 : E.ArtinGaloisNs1154 F.m F.deriv_coeff_abs_mem_lem F.q := (h3 E val_fld_2138 F).1 F.deriv_coeff_abs_mem_lem (by simp) F.q (by simp)
  have hy₁ : E.ArtinGaloisNs1154 F.m F.y F.q₁ := h2 E val_fld_1674 F.m 0 F.q F.q₁ F.y F.artin_galois_lt_lem_784 F.artin_galois_eq_lem_5574 F.artin_galois_exists_lem_758
  have hs₁ : E.ArtinGaloisNs1154 F.m F.s F.q₁ := h2 E val_fld_1674 F.m 0 F.q F.q₁ F.s F.artin_galois_eq_lem_404 F.artin_galois_eq_lem_5574 F.artin_galois_exists_lem_758
  obtain ⟨hX, hXs, -⟩ := (convex_measure_iff_lem_102 (E := X₀) (E' := fun ω k => F.CombinatoricsGraphNs270 k ω)).1 hU
  obtain ⟨h_step_hyp_7792, -⟩ := (convex_measure_iff_lem_316 (E := F.CombinatoricsGraphNs270)).1 hXs
  have core_arithmetic_prop_of_prime_lem_8 : ∀ {a : ConvexMeasureNs884 L} {q : ℕ}, E.ArtinGaloisNs1154 F.m a q → ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h.2.2.2.1⟩
  have hfix : ∀ a : ConvexMeasureNs884 L, E.ArtinGaloisNs1154 F.m a F.q₁ →
      ConvexMeasureConeNs2 (fun ω j => F.CombinatoricsGraphNs270 j ω) (core_arithmetic_prop_lem_1546 Finset.univ fun j => E.ℛ.matrix_linear_exists_lem_470 a F.q₁ (F.CombinatoricsGraphNs270 j)) := fun a ha =>
    ArtinGaloisNs36.artin_galois_eq_lem_2052 hXs _ (fun j => E.ℛ.coreArithmeticDef_824 (F.CombinatoricsGraphNs270 j) (core_arithmetic_prop_of_prime_lem_8 ha) ha.2.2.2.2 (h_step_hyp_7792 j))
      (fun j => E.ℛ.fix (F.CombinatoricsGraphNs270 j) (core_arithmetic_prop_of_prime_lem_8 ha) ha.2.2.2.2 (h_step_hyp_7792 j))
  refine ⟨⟨F.m, F.q, inferInstance, F.y, F.deriv_coeff_abs_mem_lem, X₀, F.prop_fld_1336, F.m_le_n, F.artin_galois_lt_lem_784.2.2.2.1, h_norm_lt_hyp_2.2.2.2.1, F.adm, hX,
    rfl⟩, ?_⟩
  refine ConvexMeasureIncNs.artin_galois_prop_lem_2038 hU ?_ ?_
  · intro y hy
    rcases hy with rfl | hy
    · exact E.ℛ.fix X₀ (core_arithmetic_prop_of_prime_lem_8 F.artin_galois_lt_lem_784) F.adm hX
    · rw [Set.mem_singleton_iff.1 hy]; exact E.ℛ.fix X₀ (core_arithmetic_prop_of_prime_lem_8 h_norm_lt_hyp_2) F.adm hX
  · intro z hz
    rcases hz with rfl | hz
    · exact hfix F.y hy₁
    · rw [Set.mem_singleton_iff.1 hz]; exact hfix F.s hs₁

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414.ArtinGaloisNs2084

end
