module
public import Proofs.WittVector.WittMvpolyMatrix33

@[expose] public section

namespace aux_sym_5167.AuxNs477.AuxNs306

def AuxNs2702 : Prop :=
  ∀ q : ℕ, 8 * (q + 1) * 2 ≤ 2 ^ auxDef_716 q ∧ 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((auxDef_716 q + 1) * 2) ≤ 2 ^ auxDef_7654 q

def AuxNs6358 : Prop := ∀ q : ℕ, Computable (auxDef_9730 q) ∧ Computable (auxDef_9187 q)

end aux_sym_5167.AuxNs477.AuxNs306
