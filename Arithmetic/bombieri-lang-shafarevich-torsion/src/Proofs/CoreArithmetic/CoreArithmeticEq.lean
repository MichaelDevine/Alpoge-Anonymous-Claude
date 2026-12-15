import Proofs.SchemesCurves.CanonicalHeightsSchemesCurvesStruct258
import Proofs.MatrixLinear.MatrixLinearNs1346MatrixLinearNe
set_option autoImplicit false

open Matrix in
theorem CanonicalHeights.P.core_arithmetic_eq_lem_10566 (hk : CanonicalHeights.IsMatrixLinearExistsPred430) (core_arithmetic_eq_lem_14012 : CanonicalHeights.IsAbsExistsPred30) (matrix_linear_eq_lem_8448 : CanonicalHeights.IsMatrixLinearLePred78) (alg : CanonicalHeights.ArtinGaloisStruct436) : CanonicalHeights.IsMatrixExistsPred80 := by
  refine ⟨?_, ?_⟩
  · intro g I G _ _ e Λ u H ϑ y F g' I' G' _ _ e' Λ' u' H' h_step_hyp_49074 y' F' complexAnalyticDef_42 N hN
    subst complexAnalyticDef_42
    obtain ⟨f, hf⟩ := CanonicalHeights.P.MatrixLinearNs1346.hom F.base F'.base N hN fun z a m => by
      obtain ⟨c, η, k⟩ := alg g G e' Λ u F.base I I' H _ ϑ (fun z => h_step_hyp_49074 (N *ᵥ z)) y F.matrix_linear_eq_zero_of_norm_lem_2 (CanonicalHeights.P.MatrixLinearNs1346.matrix_linear_eq_of_matrix_lem_736 F'.matrix_linear_eq_zero_of_norm_lem_2 N hN)
        (fun z => ⟨F.ne z, F'.ne _⟩) F.val F.inj (fun z n hn l => by
          obtain ⟨a', ha'⟩ := F'.base.tor (N *ᵥ z) n hn (by
            have k := hN _ l
            have k' : N *ᵥ (n • z) = n • N *ᵥ z := map_nsmul (Matrix.mulVecLin N) n z
            rwa [k'] at k)
          obtain ⟨c, hc⟩ := F'.val _ _ ha'
          exact ⟨c, _, hc⟩) z a m
      exact F'.all _ c η k
    exact ⟨f, hf, CanonicalHeights.P.MatrixLinearNs1346.matrix_linear_prop_of_matrix_lem_274 ⟨⟨h_step_hyp_49074, F'.matrix_linear_eq_zero_of_norm_lem_2, F'.ne, F'.val⟩⟩ N hN f hf⟩
  · intro g G _ e Λ u B I I' _ _ H H' y y' s s'
    exact ⟨CanonicalHeights.P.MatrixLinearNs1346.matrix_linear_eq_of_matrix_lem_474 s s', CanonicalHeights.P.MatrixLinearNs1346.matrix_det_prod_exists_lem hk core_arithmetic_eq_lem_14012 matrix_linear_eq_lem_8448 B s s'⟩
