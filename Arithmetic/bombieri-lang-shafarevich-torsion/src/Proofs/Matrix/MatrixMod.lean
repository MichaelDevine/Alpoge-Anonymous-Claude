import Proofs.NumberField.NumberFieldMatrixFinrankDefs
import Proofs.Matrix.MatrixSubmoduleLinearMapNeZero
set_option autoImplicit false

open Matrix in
theorem aux_sym_3085.P.aux_sym_4687 (hk : aux_sym_3085.aux_sym_7685) (aux_sym_6125 : aux_sym_3085.auxDef_578) (aux_sym_6683 : aux_sym_3085.auxDef_5761) (alg : aux_sym_3085.auxDef_9491) : aux_sym_3085.matrixComplexDef_72 := by
  refine ⟨?_, ?_⟩
  · intro g I G _ _ e Λ u H ϑ y F g' I' G' _ _ e' Λ' u' H' h_step_43419 y' F' aux_sym_2758 N hN
    subst aux_sym_2758
    obtain ⟨f, hf⟩ := aux_sym_3085.P.MatrixSubmoduleNs10.hom F.base F'.base N hN fun z a m => by
      obtain ⟨c, η, k⟩ := alg g G e' Λ u F.base I I' H _ ϑ (fun z => h_step_43419 (N *ᵥ z)) y F.aux_sym_6746 (aux_sym_3085.P.MatrixSubmoduleNs10.of_matrix_complex_lem_66 F'.aux_sym_6746 N hN)
        (fun z => ⟨F.ne z, F'.ne _⟩) F.val F.inj (fun z n hn l => by
          obtain ⟨a', ha'⟩ := F'.base.tor (N *ᵥ z) n hn (by
            have k := hN _ l
            have k' : N *ᵥ (n • z) = n • N *ᵥ z := map_nsmul (Matrix.mulVecLin N) n z
            rwa [k'] at k)
          obtain ⟨c, hc⟩ := F'.val _ _ ha'
          exact ⟨c, _, hc⟩) z a m
      exact F'.all _ c η k
    exact ⟨f, hf, aux_sym_3085.P.MatrixSubmoduleNs10.of_matrix_complex_lem_126 ⟨⟨h_step_43419, F'.aux_sym_6746, F'.ne, F'.val⟩⟩ N hN f hf⟩
  · intro g G _ e Λ u B I I' _ _ H H' y y' s s'
    exact ⟨aux_sym_3085.P.MatrixSubmoduleNs10.of_matrix_complex_lem_45 s s', aux_sym_3085.P.MatrixSubmoduleNs10.aux_decl_112 hk aux_sym_6125 aux_sym_6683 B s s'⟩
