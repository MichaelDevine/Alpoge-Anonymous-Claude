import Proofs.NumberField.NumberFieldDistLog4

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.Box
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

def AuxNs4018 : Prop :=
  ∀ (A : AuxStruct6) (U U' : A.M.Sub Unit), A.AuxNs457 U → A.AuxNs457 U' →
    A.AuxNs1162 (fun P => AuxStruct315.aux_decl_247 (A.aux_sym_27 P (U ⊔ U')) (A.aux_sym_27 P U ⊔ A.aux_sym_27 P U')) (fun ℓ => A.B.auxDef_9267 ℓ U U') ∧
    A.AuxNs1162 (fun P => AuxStruct315.aux_decl_247 (A.aux_sym_27 P (U ⊓ U')) (A.aux_sym_27 P U ⊓ A.aux_sym_27 P U')) (fun ℓ => A.B.auxDef_9267 ℓ U U')

end aux_sym_5167.aux_sym_10058.AuxNs263.Box
