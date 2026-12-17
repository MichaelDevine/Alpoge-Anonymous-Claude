import Proofs.IntermediateField.IntermediateFieldMvpolyPoly5
import Proofs.Derivation.DerivationMvpolyPolyEq

open aux_sym_4033.aux_sym_7037
namespace aux_sym_7646.W

theorem aux_lem_3109 : AuxStruct3 → computableDef_20 → mvpolyPolyAevalDef_4 := fun _ e =>
  ⟨fun σ => (σ * σ + 1) ^ σ, ((e _ _).2 ((e _ _).2 ((e _ _).2 Computable.id Computable.id).2.1 (Computable.const 1)).1 Computable.id).2.2.1,
    fun σ c h _ _ _ _ _ _ G x t => aux_sym_4170.aux_decl_21 σ ((Fintype.card_fin c).trans_le h) G x t⟩
end aux_sym_7646.W
