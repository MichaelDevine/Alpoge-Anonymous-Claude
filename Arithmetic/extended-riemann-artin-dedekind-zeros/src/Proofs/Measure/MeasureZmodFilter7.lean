module
public import Proofs.Measure.MeasureZmodFilter22

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs3708

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

def zmodFinsetDef_14 {G : Type} {κ m : ℕ} (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (N N₁ : ℕ) (γ : G → aux_sym_8954 𝓔 N)
    (D : auxDef_993 G κ m → ZMod N₁) : G → aux_sym_8954 𝓔 N :=
  fun g => zmodFinsetDef_5 (γ g) fun β : AuxStruct196 κ m => D ((g, β.1), β.2)

end AuxNs3708

end aux_sym_10207.AuxNs77
