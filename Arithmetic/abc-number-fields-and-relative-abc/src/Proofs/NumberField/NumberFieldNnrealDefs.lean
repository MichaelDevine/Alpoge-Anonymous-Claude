import Proofs.NumberField.NumberFieldDistExpDefs8

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387 aux_sym_7135 AuxNs163)
open aux_sym_5167.E.AuxStruct286 (aux_sym_6278 nnrealDef_157)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

class AuxNs75 (σ : Type) where
  int : σ → Bool

variable {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
instance {dep : ι → ℕ} : AuxNs75 (AuxStruct196 dep) := ⟨Prod.snd⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887
