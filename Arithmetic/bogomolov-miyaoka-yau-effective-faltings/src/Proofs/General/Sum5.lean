import Proofs.Galois.GaloisIntermediateFieldValuation6

namespace aux_sym_5167.AuxNs6291

theorem aux_lem_6053 (s : SumStruct5) (c : AuxNs2638) : ValuationNormNnrealStruct := by
  have h_step_6245 : valuationSubmoduleNnrealDef_2 := s.sub
  have h_step_17634 : valuationMatrixDetDef_4 := s.fld_1397
  have h_step_21351 : valuationSubmoduleNnrealDef_8 := s.common h_step_6245 h_step_17634
  have h_step_3045 : valuationSubmoduleNnrealDef_4 := s.inter h_step_21351
  have h_step_31490 : valuationSubmoduleLinearMapDef := s.fld_1721 h_step_6245
  have h_step_37219 : valuationFinrankSubmoduleDef := s.fld_564 h_step_6245 h_step_17634 h_step_21351 h_step_31490
  have h_step_42341 : valuationMatrixDetDef_2 := s.fld_1110 h_step_17634 h_step_21351
  have h_step_48645 : galoisFinsetDef := s.level
  have h_step_6778 : algHomDef_199 := s.move
  have h_step_23024 : auxDef_12678 := s.extend c h_step_48645
  have h_step_35292 : auxDef_13425 := s.restr c h_step_23024
  have h_step_7400 : auxDef_13804 := s.aux_sym_4795 c h_step_35292
  have h_step_28471 : algHomDef_246 := s.residue c h_step_35292
  have h_step_43921 : algHomDef_271 := s.conj c h_step_48645 h_step_35292
  have h_step_438 : auxDef_1207 := s.both c h_step_48645 h_step_35292 h_step_7400
  have h_step_31790 : auxDef_9244 := s.map₂ h_step_48645 h_step_438
  have h_step_33591 : auxDef_1342 := s.off c h_step_35292 h_step_7400
  have h_step_27366 : finsetDef_446 := s.finite c h_step_48645 h_step_35292
  have h_step_47139 : auxDef_13211 := s.fld_1035 c h_step_48645 h_step_35292 h_step_7400 h_step_27366 h_step_33591
  have h_step_39217 : finrankSumDef_5 := s.sum c h_step_35292 h_step_7400 h_step_33591 h_step_47139
  have h_step_53840 : auxDef_13216 := s.frame c h_step_35292 h_step_7400
  have h_step_48750 : auxDef_11907 := s.product c h_step_48645 h_step_35292 h_step_7400 h_step_47139 h_step_39217
  have h_step_7068 : algHomDef_41 := s.inv c h_step_48645 h_step_35292 h_step_7400 h_step_6778 h_step_43921 h_step_27366 h_step_47139 h_step_39217
  have h_step_16649 : algHomNnrealDef_7 := s.aux_sym_939 c h_step_48645 h_step_35292 h_step_7400 h_step_43921
  have h_step_20086 : valuationNnrealDef_6 := by
    intro Ω V V' _ _ _ _ _ b
    exact ⟨h_step_6245 Ω V b, h_step_17634 Ω V b, h_step_21351 Ω V b, h_step_3045 Ω V b, h_step_31490 Ω V V' b, h_step_37219 Ω V b,
      h_step_42341 Ω V b⟩
  have h_step_7274 : auxDef_5672 := by
    intro L Ω _ _ _ t hb
    exact { fld_1035 := h_step_47139 L Ω t hb, map₂ := h_step_31790 L Ω t hb, both := h_step_438 L Ω t hb, off := h_step_33591 L Ω t hb
            finite := h_step_27366 L Ω t hb, product := h_step_48750 L Ω t hb, move := h_step_6778 L Ω t hb
            conj := h_step_43921 L Ω t hb, inv := h_step_7068 L Ω t hb, residue := h_step_28471 L Ω t hb
            aux_sym_4795 := h_step_7400 L Ω t hb, level := h_step_48645 L Ω t hb, aux_sym_939 := h_step_16649 L Ω t hb
            aux_sym_7738 := fun N => by
              obtain ⟨hc, π, hπ⟩ := h_step_35292 L Ω t hb N
              exact ⟨hc, π, hπ.1, hπ.2.1, hπ.2.2, h_step_39217 L Ω t hb N π hπ, h_step_53840 L Ω t hb N π hπ⟩ }
  have h_step_53143 : submoduleNnrealDef_10 := s.fld_94 h_step_20086 h_step_7274
  have h_step_21027 : linIndepNnrealDef := s.fld_1538 h_step_20086 h_step_7274 h_step_53143
  have h_step_26021 : submoduleNnrealDef_4 := s.fld_274 h_step_20086 h_step_7274 h_step_53143 h_step_21027
  have h_step_24368 : submoduleNnrealDef_7 := s.fld_1572 h_step_20086 h_step_7274 h_step_21027
  have h_step_7562 : submoduleNnrealProdDef := s.dProd h_step_20086 h_step_7274 h_step_21027
  have h_step_55196 : submoduleLinearMapNnrealDef_2 := s.fld_857 h_step_20086 h_step_7274 h_step_53143 h_step_21027 h_step_24368
  have h_step_21918 : finrankSubmoduleLinearMapDef_6 := s.fld_2993 h_step_20086 h_step_7274 h_step_53143 h_step_21027 h_step_55196
  have h_step_19875 : submoduleNnrealDef_6 := s.fld_489 h_step_20086 h_step_7274 h_step_53143 h_step_21027 h_step_7562 h_step_55196 h_step_21918
  have h_step_29892 : submoduleNnrealDef_3 := s.fld_1986 h_step_20086 h_step_7274 h_step_53143 h_step_21027 h_step_26021
  have h_step_21672 : matrixLinIndepNnrealDef := s.fld_2629 h_step_20086 h_step_7274
  have h_step_16892 : finrankLinIndepNnrealDef := s.fld_741 h_step_20086 h_step_7274 c h_step_53143 h_step_21027 h_step_21672
  have h_step_23291 : linIndepNnrealDef_2 := s.fld_55 h_step_20086 h_step_7274 h_step_53143 h_step_21027 h_step_21672
  have h_step_9080 : submoduleLinIndepNnrealDef := s.fld_1402 h_step_20086 h_step_7274 c h_step_53143 h_step_21027 h_step_26021
  have h_step_28399 : finrankSubmoduleNnrealDef_3 := s.fld_2625 h_step_20086 h_step_7274 c h_step_53143 h_step_21027 h_step_26021 h_step_23291 h_step_9080
  have h_step_11844 : finrankSubmoduleNnrealDef_2 := s.fld_1192 h_step_20086 h_step_7274 h_step_53143 h_step_21027 h_step_26021 h_step_55196 h_step_29892 h_step_19875 h_step_28399
  have h_step_35054 : submoduleLinearMapNnrealDef := s.aux_sym_7271 h_step_20086 h_step_7274 h_step_53143 h_step_21027 h_step_26021 h_step_55196 h_step_21918 h_step_29892 h_step_11844
  refine ⟨h_step_20086, h_step_7274, ?_⟩
  intro L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _
  exact ⟨h_step_53143 L Ω t hb V V' V'', h_step_21027 L Ω t hb V V' V'', h_step_26021 L Ω t hb V V' V'',
    h_step_24368 L Ω t hb V V' V'', h_step_55196 L Ω t hb V V' V'', h_step_21918 L Ω t hb V V' V'',
    h_step_19875 L Ω t hb V V' V'', h_step_7562 L Ω t hb V V' V'', h_step_11844 L Ω t hb V V' V'',
    h_step_29892 L Ω t hb V V' V'', h_step_35054 L Ω t hb V V' V'', h_step_21672 L Ω t hb V V' V'',
    h_step_16892 L Ω t hb V V' V''⟩

end aux_sym_5167.AuxNs6291
