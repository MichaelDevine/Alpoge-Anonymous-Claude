module
public import Proofs.ArtinGalois.ArtinGaloisNs1414ArtinGalois458
public import Proofs.ArtinGalois.ArtinGaloisNs1414ArtinGaloisEq
public import Proofs.ConvexMeasure.ArtinGaloisNs1624ConvexMeasureLt
public import Proofs.ConvexMeasure.ArtinGaloisNs2494ConvexMeasureLt
public import Proofs.ArtinGalois.ConvexMeasureIncNsConvexMeasureEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_1284 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ → ∀ j : Fin F.M,
      E.S.b F.artinGaloisDef_632 (E.artinGaloisDef_548 (E.ℛ.matrix_linear_exists_lem_470 F.deriv_coeff_abs_mem_lem F.q F.X)) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.matrix_linear_exists_lem_470 F.y F.q (core_arithmetic_eq_lem_22754 F j)) (E.artinGaloisDef_548 (E.ℛ.matrix_linear_exists_lem_470 F.deriv_coeff_abs_mem_lem F.q (core_arithmetic_eq_lem_22754 F j))) := by
  intro κ k
  refine ⟨0, ?_⟩
  intro E _ F _ j
  obtain ⟨g, hg⟩ := PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.conj F.deriv_norm_eventually_lem (artin_galois_eq_lem_3320 F j)
  have h_le_hyp_11190 : convex_measure_eq_lem_1760 g F.X = core_arithmetic_eq_lem_22754 F j := congrArg (fun Z : towerBound → _ => fun ω => (Z ω).1) hg
  have hX : MatrixLinearNs1134 F.X := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E' := fun ω k => F.CombinatoricsGraphNs270 k ω) F.deriv_norm_eventually_lem
  have hy : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m F.y :=
    ⟨F.prop_fld_1336, F.m_le_n, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, ArtinGaloisNs1624.convex_measure_le_lem_3034 (E := E) fun τ j' => by
      unfold artinGaloisDef_1080
      split_ifs
      exacts [F.val_le_lem_24.trans F.r_le, Nat.zero_le _]⟩
  have hz : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m F.deriv_coeff_abs_mem_lem :=
    ⟨F.prop_fld_1336, F.m_le_n, E.g, E.exp_eventually_lem_18, E.prop_fld_2382,
      ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_prop_lem_1750 E
        (fun τ j' k' => ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_le_lem_1258 E F.r (fun _ _ k'' => F.prop_fld_866 k'') τ j' k')
        (fun τ j' k' => ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_le_lem_1038 E F.r (fun _ _ => F.val_fld_1466) τ j' k')
        (fun τ j' k' hk => ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_eq_zero_lem_206 E _ (le_trans F.r_le hk) τ j')⟩
  have mvpolyPolyMvpolyDef_202 : E.ℛ.matrix_linear_exists_lem_470 F.y F.q (core_arithmetic_eq_lem_22754 F j) = g • F.artinGaloisDef_632 := by
    rw [← h_le_hyp_11190]
    exact ((E.ℛ.eqv hy F.adm) g F.X hX).symm
  have complexAnalyticDef_58 : E.ℛ.matrix_linear_exists_lem_470 F.deriv_coeff_abs_mem_lem F.q (core_arithmetic_eq_lem_22754 F j) = g • E.ℛ.matrix_linear_exists_lem_470 F.deriv_coeff_abs_mem_lem F.q F.X := by
    rw [← h_le_hyp_11190]
    exact ((E.ℛ.eqv hz F.adm) g F.X hX).symm
  have matrix_linear_exists_lem_288 : ∀ u : E.w.W.M.F, E.artinGaloisDef_548 (g • u) = g • E.artinGaloisDef_548 u := by
    intro u
    unfold SchemesCurvesNs564.artinGaloisDef_548
    rw [← smul_comm g E.A u]
    exact ConvexMeasureIncNs.artin_galois_eq_lem_2948 (S := E.S) g _
  rw [mvpolyPolyMvpolyDef_202, complexAnalyticDef_58, matrix_linear_exists_lem_288, ConvexMeasureIncNs.core_arithmetic_eq_lem_3396 (S := E.S)]
  have IsConvexMeasureExistsPred82 : (0 : ℝ) ≤ E.Z ^ k := pow_nonneg (le_trans (by norm_num) E.prop_fld_1142) k
  have hβ : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg E.g.val_fld_5168.le (inv_nonneg.mpr IsConvexMeasureExistsPred82)
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414

end
