import Statements.EffectiveFaltingsDefinitions
import Proofs.General.AuxLemmas881
import Proofs.General.AuxLeLemmas80

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldBoundsProof

open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs5844 AuxNs3019.AuxNs3294 aux_sym_5167.AuxNs2305.AuxNs3294 in
theorem sumBound_eq (a : ℕ → ℕ) : auxDef_4561 a = fun g d => a (g + d) := rfl

theorem aux_sym_1626 : EffectiveFaltings.AbelianSetting.OffCosetsWith (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[5] aux_sym_5167.AuxNs5844.vojtaConstInternal)
      (fun g d => aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[5] aux_sym_5167.AuxNs5844.vojtaConstInternal (g + d)) ↔
    (type_of% @_root_.AuxNs4536.offCosets) := by
  rw [sumBound_eq]
  exact AuxNs3476.aux_sym_5990 _ _

theorem statementWith_five_jumps : EffectiveFaltings.StatementWith (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[5] aux_sym_5167.AuxNs5844.vojtaConstInternal) :=
  ⟨(aux_sym_5167.AuxNs2305.AuxNs3294.computable_lem_286 5).1, aux_sym_1626.mpr _root_.AuxNs4536.offCosets,
    fun b => aux_sym_5167.IteratedHeightBounds.aux_sym_6674 5 b⟩

theorem aux_sym_8590 : EffectiveFaltings.Statement :=
  ⟨⟨_, statementWith_five_jumps⟩, AuxNs3476.aux_sym_8186.mpr _root_.AuxNs4536.additionLawsExist⟩

end FieldBoundsProof

end
