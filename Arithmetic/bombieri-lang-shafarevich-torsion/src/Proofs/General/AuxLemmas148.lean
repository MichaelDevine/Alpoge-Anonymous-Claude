import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly30
import Proofs.Derivation.DerivationMvpolyMatrixEq3

set_option autoImplicit false
namespace AuxNs2186.AuxNs4050
theorem aux_sym_2234 (aux_sym_7649 : aux_sym_9017.auxDef_12162) : AuxNs2186.mvpolyAevalDef_88 := by
  intro k K _ _ _ _ fg σ _ _ z D aux_sym_4243 O y aux_sym_7136 ⟨yo, D', f, aux_sym_4428⟩
  obtain ⟨n, ch⟩ := (aux_sym_7649 k K fg σ y f.tb).2 z D aux_sym_4243
  exact ⟨n, aux_sym_8914 yo aux_sym_4428 (ch D' f), fun π un p p0 => aux_sym_61 aux_sym_7136 f.dual aux_sym_4428 un _ p p0 le_rfl⟩
end AuxNs2186.AuxNs4050
