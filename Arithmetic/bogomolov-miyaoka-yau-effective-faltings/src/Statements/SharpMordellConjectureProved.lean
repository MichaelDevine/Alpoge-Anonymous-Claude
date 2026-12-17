import Statements.SharpMordellConjectureDefinitions
import Proofs.General.AuxLemmas934
import Proofs.General.AuxLemmas908
import Proofs.General.AuxEqLemmas15
import Proofs.General.AuxLemmas964

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace SharpMordellConjectureProof

theorem aux_sym_1626 : _root_.SharpMordellConjecture.Statement ↔
    (((type_of% @_root_.aux_sym_5167.AuxNs2369.sharpMordellExplicit_ack) ∧
      (type_of% @_root_.aux_sym_5167.AuxNs2369.sharpMordellAllWith_ack)) ∧
    ((type_of% @_root_.aux_sym_5167.AuxNs2369.psiExists) ∧
      (type_of% @_root_.aux_sym_5167.AuxNs2369.sharpMordellAll) ∧
      (type_of% @_root_.aux_sym_5167.AuxNs2369.finiteBad)) ∧
    ((type_of% @_root_.aux_sym_5167.AuxNs2369.aux_lem_277) ∧
      (type_of% @_root_.aux_sym_5167.AuxNs2369.mordell_comparable) ∧
      (type_of% @_root_.aux_sym_5167.AuxNs2369.psiOfOne) ∧
      (type_of% @_root_.aux_sym_5167.AuxNs2369.sharpMordellAllWith_nested)) ∧
    ((type_of% @_root_.aux_sym_5167.AuxNs2369.aux_lem_3872) ∧
      (type_of% @_root_.aux_sym_5167.AuxNs2369.sharpMordellDisc_nested) ∧
      (type_of% @_root_.aux_sym_5167.AuxNs2369.discsOfWeil) ∧
      (type_of% @_root_.aux_sym_5167.AuxNs2369.discHeight_isGLB)) ∧
    ((type_of% @_root_.aux_sym_5167.AuxNs2369.sharpMordellWith_ack) ∧
      (type_of% @_root_.aux_sym_5167.AuxNs2369.discMordell_ack) ∧
      (type_of% @_root_.aux_sym_5167.AuxNs2369.aux_lem_22832) ∧
      (type_of% @_root_.aux_sym_5167.AuxNs2369.aux_lem_9980) ∧
      (type_of% @_root_.aux_sym_5167.AuxNs2369.aux_lem_7505)) ∧
    ((type_of% @_root_.aux_sym_5167.AuxNs2369.weilOfDiscs) ∧
      (type_of% @_root_.aux_sym_5167.AuxNs2369.psiFibre) ∧
      (type_of% @_root_.aux_sym_5167.AuxNs2369.sharpMordell)) ∧
    ((type_of% @_root_.aux_sym_5167.AuxNs2369.pointedHeight) ∧
      (type_of% @_root_.aux_sym_5167.AuxNs2369.aux_lem_32685) ∧
      (type_of% @_root_.aux_sym_5167.AuxNs2369.aux_decl_780)) ∧
    ((type_of% @_root_.aux_sym_5167.aux_sym_7962.pointHeightDiagonal) ∧
      (type_of% @_root_.aux_sym_5167.aux_sym_7962.pairHeightDiagonal))) :=
  and_congr NumberFieldNs3.aux_iff_lem_703
    (and_congr NumberFieldNs3.aux_iff_lem_1938
    (and_congr NumberFieldNs3.aux_iff_lem_154
    (and_congr NumberFieldNs3.number_field_iff_lem
    (and_congr NumberFieldNs3.aux_iff_lem_823
    (and_congr NumberFieldNs3.aux_iff_lem_1566
    (and_congr NumberFieldNs3.aux_iff_lem_618
    NumberFieldNs3.aux_iff_lem_241))))))

theorem aux_sym_8590 : SharpMordellConjecture.Statement :=
  aux_sym_1626.mpr ⟨⟨@_root_.aux_sym_5167.AuxNs2369.sharpMordellExplicit_ack, @_root_.aux_sym_5167.AuxNs2369.sharpMordellAllWith_ack⟩,
    ⟨@_root_.aux_sym_5167.AuxNs2369.psiExists, @_root_.aux_sym_5167.AuxNs2369.sharpMordellAll, @_root_.aux_sym_5167.AuxNs2369.finiteBad⟩,
    ⟨@_root_.aux_sym_5167.AuxNs2369.aux_lem_277, @_root_.aux_sym_5167.AuxNs2369.mordell_comparable, @_root_.aux_sym_5167.AuxNs2369.psiOfOne, @_root_.aux_sym_5167.AuxNs2369.sharpMordellAllWith_nested⟩,
    ⟨@_root_.aux_sym_5167.AuxNs2369.aux_lem_3872, @_root_.aux_sym_5167.AuxNs2369.sharpMordellDisc_nested, @_root_.aux_sym_5167.AuxNs2369.discsOfWeil, @_root_.aux_sym_5167.AuxNs2369.discHeight_isGLB⟩,
    ⟨@_root_.aux_sym_5167.AuxNs2369.sharpMordellWith_ack, @_root_.aux_sym_5167.AuxNs2369.discMordell_ack, @_root_.aux_sym_5167.AuxNs2369.aux_lem_22832, @_root_.aux_sym_5167.AuxNs2369.aux_lem_9980, @_root_.aux_sym_5167.AuxNs2369.aux_lem_7505⟩,
    ⟨@_root_.aux_sym_5167.AuxNs2369.weilOfDiscs, @_root_.aux_sym_5167.AuxNs2369.psiFibre, @_root_.aux_sym_5167.AuxNs2369.sharpMordell⟩,
    ⟨@_root_.aux_sym_5167.AuxNs2369.pointedHeight, @_root_.aux_sym_5167.AuxNs2369.aux_lem_32685, @_root_.aux_sym_5167.AuxNs2369.aux_decl_780⟩,
    ⟨@_root_.aux_sym_5167.aux_sym_7962.pointHeightDiagonal, @_root_.aux_sym_5167.aux_sym_7962.pairHeightDiagonal⟩⟩

end SharpMordellConjectureProof
