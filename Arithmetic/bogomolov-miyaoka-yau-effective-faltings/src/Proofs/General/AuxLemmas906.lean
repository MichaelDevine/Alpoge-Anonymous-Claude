import Proofs.NumberField.NumberFieldPlaceMvpoly86
import Proofs.General.AuxDefs45
import Proofs.General.AuxLemmas680
import Proofs.LaurentSeries.LaurentLocalRingRingHomNe
import Proofs.LaurentSeries.LaurentLocalRingRingHomEq2
import Proofs.Valuation.ValuationLaurentLocalRingNe
import Proofs.Valuation.ValuationPolyLaurentEq2
import Proofs.MvPolynomial.MvpolyLaurentLocalRing4
import Proofs.LaurentSeries.LaurentLocalRingRingHomEq
import Proofs.IntermediateField.IntermediateFieldMvpolyLaurentEq
import Proofs.General.AuxLemmas674
import Proofs.General.AuxLemmas764

namespace aux_sym_5167.aux_sym_7962.AuxNs3697
open AuxNs3968.AuxNs4853 AuxNs3968.AuxNs204

theorem aux_lem_29111 (r : aux_decl_618) (aux_sym_5318 : AuxNs1907.AuxNs5867) (aux_sym_8097 : aux_decl_999 → ringHomComplexContinuousDef)
    (size : aux_decl_999 → complexLogFinsetDef) : auxDef_7635 := by
  obtain ⟨point, -, aux_sym_9131, -, aux_sym_10631, aux_sym_8956, height, weights, last, -⟩ := r
  exact aux_lem_17949 aux_sym_10631 aux_sym_8956 Cone.aux_lem_19535 (aux_sym_5318.top ⟨(AuxNs896.aux_lem_220 aux_sym_8186).aux_sym_8474, aux_decl_89, point, aux_sym_9131,
    AuxNs6319, AuxNs3558, AuxNs5496 AuxNs3558, AuxNs5884, AuxNs4509 aux_decl_89,
    AuxNs1580 aux_decl_89 (AuxNs3773 AuxNs5779.aux_sym_7389.aux_sym_1774 AuxNs5779.aux_sym_6138 AuxNs3558)⟩) (aux_sym_8097 point)
    (size point) weights Cone.aux_lem_33339 height last

end aux_sym_5167.aux_sym_7962.AuxNs3697
