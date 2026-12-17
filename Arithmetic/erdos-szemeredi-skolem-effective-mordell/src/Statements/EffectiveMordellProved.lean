import Statements.EffectiveMordellDefinitions
import Proofs.NumberField.NumberFieldMod27
import Proofs.General.AuxLemmas663

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace EffectiveMordellProof

theorem aux_sym_10254 : EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus ↔ _root_.aux_sym_5167.AuxNs2369.auxDef_12600 :=
  forall_congr' fun G => iff_congr Iff.rfl (and_congr Iff.rfl (IntermediateFieldMvpolyNs55.model G))

theorem aux_sym_1626 : EffectiveMordell.Statement ↔
    ((type_of% @_root_.aux_sym_5167.AuxNs1710.aux_sym_3472) ∧ (type_of% @_root_.aux_sym_5167.AuxNs2369.aux_sym_10254)) :=
  and_congr (Iff.of_eq IntermediateFieldMvpolyNs55.aux_eq_lem_11606.2.2.2.2.2.1) aux_sym_10254

theorem aux_sym_8590 : EffectiveMordell.Statement :=
  aux_sym_1626.mpr ⟨_root_.aux_sym_5167.AuxNs1710.aux_sym_3472, _root_.aux_sym_5167.AuxNs2369.aux_sym_10254⟩

theorem row : EffectiveMordell.JointStatement := IntermediateFieldMvpolyNs55.row aux_sym_8590

end EffectiveMordellProof

end
