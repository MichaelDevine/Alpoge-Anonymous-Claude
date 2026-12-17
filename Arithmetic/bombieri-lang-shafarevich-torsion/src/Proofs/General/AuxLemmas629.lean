import Proofs.General.AuxLemmas573
import Proofs.General.AuxLemmas162
import Proofs.MvPolynomial.Mvpoly3
import Proofs.MvPolynomial.MvpolyMatrixDet52
import Proofs.General.AuxLemmas378
import Proofs.Topology.FilterContinuousDist
import Proofs.Measure.MeasureIntegralComplexLe3
import Proofs.Measure.MeasureFilterDist9
import Proofs.Topology.ComplexEventuallyFilter
import Proofs.Measure.MeasureMvpolyPolyLe2
import Proofs.MvPolynomial.MvpolyPolyAlgHomEq13
import Proofs.MvPolynomial.MvpolyAlgHomComplex7
import Proofs.General.AuxLemmas161
import Proofs.General.AuxLemmas196

open aux_sym_5167.AuxNs5459

namespace aux_sym_7646

theorem aux_lem_33190 : AuxStruct307 where
  resolve := aux_lem_4162
  fld_2293 := aux_lem_3089
  fld_1949 := aux_lem_14510
  fld_2392 := aux_lem_30620
  fld_353 := aux_lem_23462
  fld_2389 := aux_lem_6189
  aux_sym_6131 := aux_lem_11714
  fld_241 := aux_lem_14986
  fld_1898 := aux_lem_1690
  fld_2488 := aux_lem_17264

theorem aux_lem_16859 : aux_decl_844 :=
  have z := aux_sym_4033.aux_lem_25859
  have s := aux_sym_7389
  have aux_sym_6886 := s.aux_sym_10536 z.aux_sym_5244
  have aux_sym_10448 := s.aux_sym_3757 aux_sym_6886
  ⟨z, aux_sym_6886, s.aux_sym_7564, s.aux_sym_2904 z.aux_sym_5244 z.aux_sym_1723 aux_sym_10448 (s.aux_sym_9314 z.aux_sym_5244 (s.aux_sym_3109 z.aux_sym_5244
    (s.aux_sym_4432 z.aux_sym_5244 s.aux_sym_6864) (s.aux_sym_558 z.aux_sym_1723 aux_sym_10448))), s.aux_sym_456 z.aux_sym_5244,
    s.pointwise z.aux_sym_1723 z.aux_sym_4316, s.aux_sym_4562 z.aux_sym_1723 z.aux_sym_4316,
    aux_sym_4033.aux_lem_4964.aux_sym_1781 z.aux_sym_4316 z.aux_sym_1723 z.aux_sym_10591 z.aux_sym_8161 aux_sym_4033.aux_lem_20444.aux_sym_7306⟩

theorem aux_lem_5789 : AuxStruct32 :=
  ⟨aux_sym_9017.Top.aux_lem_1220, aux_sym_9017.Top.aux_lem_16568, aux_sym_9017.Top.aux_lem_4010, aux_sym_9017.Top.aux_lem_7810, aux_sym_9017.Top.aux_lem_21053, aux_sym_9017.Top.aux_lem_2246,
    aux_sym_9017.Top.aux_lem_7714, aux_sym_9017.Top.aux_lem_796, aux_sym_9017.Top.aux_lem_14536, aux_sym_9017.Top.aux_lem_17814, aux_sym_9017.Top.aux_lem_19403⟩

theorem aux_decl_455 : intermediateFieldAlgHomCoeffDef ∧ intermediateFieldMvpolyIdealDef_10 := aux_lem_1076 aux_sym_6542 aux_lem_5789 aux_lem_1165 aux_sym_6589 aux_lem_16859 aux_lem_33190

theorem aux_sym_10329 : intermediateFieldMvpolyIdealDef_10 := aux_decl_455.2

end aux_sym_7646
