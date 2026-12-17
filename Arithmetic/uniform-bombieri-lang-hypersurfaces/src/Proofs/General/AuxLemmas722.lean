import Proofs.Measure.MeasureIntermediateFieldMvpoly8
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly92
import Proofs.General.AuxLemmas703

namespace aux_sym_5167.aux_sym_7962
open aux_sym_279

theorem AuxNs5282.aux_sym_5141 : AuxNs5282.AuxStruct306 :=
  ⟨AuxNs20.aux_sym_7389.aux_sym_614 aux_sym_8186 aux_sym_9519.separation AuxNs20.aux_sym_7389.aux_sym_1906, AuxNs20.aux_sym_7389.fld_343⟩

theorem AuxNs20.aux_sym_1828 : AuxNs20.complexOptionSumDef_7 :=
  have s := AuxNs20.aux_sym_7389
  s.aux_sym_1828 aux_sym_8186 (s.aux_sym_5712 aux_sym_8186 aux_decl_378 (s.saturation s.fld_1144) (s.aux_sym_1557 aux_sym_8186)
    (s.aux_sym_7183 aux_sym_8186 s.fld_1280) (s.aux_sym_394 aux_sym_8186)) (s.pointCount aux_sym_8186) (s.aux_sym_1299 aux_sym_8186)
    (s.aux_sym_7500 aux_sym_8186 s.fld_343 AuxNs5282.aux_sym_5141.aux_sym_614)

theorem aux_sym_279.aux_sym_2615 : aux_sym_279.derivationSubalgebraComplexDef_4 :=
  have aux_sym_10485 := aux_lem_31369 aux_sym_4310.aux_sym_4316 aux_lem_1690
  aux_lem_16223 aux_sym_8186 aux_sym_4310.cover aux_lem_1690 aux_sym_10485 (aux_lem_25889 aux_lem_1690 aux_sym_10485)
    (aux_lem_21787 aux_sym_4310.bounded aux_lem_1690)
    (aux_lem_1630 aux_sym_4310.aux_sym_1741 aux_sym_4310.aux_sym_7218 aux_lem_1690)

theorem Core.aux_sym_5141 : Core.AuxStruct306 := by
  have s := aux_sym_116.aux_sym_7389
  have aux_sym_2842 := s.aux_sym_2842 aux_sym_8186
  have aux_sym_4992 := s.aux_sym_4992 aux_sym_8186
  have aux_sym_7572 := s.aux_sym_7572 aux_sym_8186 aux_sym_2842
  have aux_sym_1624 := s.aux_sym_1624 aux_sym_8186 aux_sym_2842 aux_sym_4992 aux_sym_7572
  have aux_sym_6452 := s.aux_sym_6452 aux_sym_8186 aux_sym_2842 aux_sym_4992 aux_sym_7572 aux_sym_1624
  have aux_sym_8654 := s.aux_sym_8654 aux_sym_8186 aux_sym_9519 s.fld_1874
  have aux_sym_10674 := s.aux_sym_10674 aux_sym_8186 aux_sym_9519 aux_sym_2842 aux_sym_7572 aux_sym_8654
  have aux_sym_8082 := s.aux_sym_8082 aux_sym_8186 aux_sym_1624 aux_sym_6452 aux_sym_10674
  have aux_sym_9955 := s.aux_sym_9955 aux_sym_8186 aux_sym_2842 aux_sym_7572 aux_sym_1624 aux_sym_10674 (s.aux_sym_9675 aux_sym_8186)
    (s.aux_sym_4199 aux_sym_8186 aux_sym_8431 (s.evaluation aux_sym_8186))
  have aux_sym_4093 := s.aux_sym_4093 aux_sym_8186 aux_sym_1624 aux_sym_8654 aux_sym_8082 aux_sym_9955 s.aux_sym_3118 s.aux_sym_5803
  exact ⟨aux_sym_2842, aux_sym_4992, aux_sym_7572, aux_sym_1624, aux_sym_6452, s.common aux_sym_8186, s.aux_sym_9720 aux_sym_8186 aux_sym_9519 aux_sym_7572 aux_sym_1624, aux_sym_8654,
    aux_sym_10674, aux_sym_8082, s.evaluation aux_sym_8186, s.aux_sym_9675 aux_sym_8186, aux_sym_9955, s.aux_sym_5803, aux_sym_4093,
    s.dual aux_sym_8186 aux_sym_1624 aux_sym_8654 aux_sym_10674 aux_sym_4093, s.lowerBound aux_sym_8186 aux_sym_7572 (s.diamond aux_sym_8186 aux_sym_9519 aux_decl_378),
    s.limit s.fld_1874, AuxNs362.aux_sym_7389.aux_sym_10411, AuxNs20.aux_sym_7389.aux_sym_1299 aux_sym_8186, AuxNs20.aux_sym_1828, aux_sym_279.aux_sym_2615,
    aux_lem_1674⟩

end aux_sym_5167.aux_sym_7962
