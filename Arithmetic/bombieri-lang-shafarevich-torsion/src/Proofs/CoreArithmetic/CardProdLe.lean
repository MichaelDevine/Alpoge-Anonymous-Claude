import Proofs.SchemesCurves.CanonicalHeightsSchemesCurvesStruct258
import Proofs.MatrixLinear.MatrixLinearNs1346MatrixLinearNe
set_option autoImplicit false

theorem CanonicalHeights.P.card_prod_le_lem_40 : CanonicalHeights.IsArtinGaloisExistsPred568 := by
  intro g I G _ _ e Λ u H ϑ y F g' I' G' _ _ e' Λ' u' H' h_step_hyp_49074 y' F' complexAnalyticDef_42
  subst complexAnalyticDef_42
  obtain ⟨Φ, hΦ⟩ := CanonicalHeights.P.MatrixLinearNs1346.split g g'
  obtain ⟨H₂, s⟩ := CanonicalHeights.P.MatrixLinearNs1346.matrix_linear_exists_of_matrix_lem_52 Φ (⟨⟨ϑ, F.matrix_linear_eq_zero_of_norm_lem_2, F.ne, F.val⟩⟩ : CanonicalHeights.WittSubspaceNs1120 e' Λ u H y)
    (⟨⟨h_step_hyp_49074, F'.matrix_linear_eq_zero_of_norm_lem_2, F'.ne, F'.val⟩⟩ : CanonicalHeights.WittSubspaceNs1120 e' Λ' u' H' y')
  refine ⟨_, _, H₂, CanonicalHeights.P.MatrixLinearNs1346.matrix_linear_prop_lem_966 Φ F.base F'.base, s, fun z z' => ⟨?_, fun p => ?_⟩⟩
  · rw [CanonicalHeights.P.MatrixLinearNs1346.matrix_linear_iff_lem_220, hΦ]
  · rw [CanonicalHeights.P.MatrixLinearNs1346.matrix_linear_iff_lem_1268, hΦ]
