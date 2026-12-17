import Proofs.Scheme.SchemeMvpolySubmodule3
import Proofs.Scheme.SchemeSheafLocalizationLe

namespace aux_sym_5167.AuxNs99
open AuxNs6202

set_option linter.unusedVariables false in
theorem aux_lem_12631 (h : AuxStruct112) : AuxNs256 := by
  intro F _ _
  refine ⟨fun ι _ ρ hρ => ?_, fun M => ⟨fun U A hU h hA h0 => aux_decl_450 M hU hA h0, fun F' _ i M' h => ?_⟩⟩
  · obtain ⟨M, U, hU⟩ := aux_lem_18434 ρ hρ
    refine ⟨M, U, hU, fun y => ?_⟩
    obtain ⟨W, hW⟩ := aux_lem_25855 M y
    exact ⟨W, hW.1, fun j hj hA => hW.aux_sym_208 (hU j hj) hA⟩
  · obtain ⟨π, hπ, e⟩ := aux_lem_12589 M i M' h
    exact ⟨π, hπ, fun y => (scheme_alg_hom_iff_of_ring_hom_lem M i M' π y).2 e⟩

end aux_sym_5167.AuxNs99
