import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation22

namespace aux_sym_5167.aux_sym_311
open aux_sym_4157

def auxDef_9510 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.prodDef_20 m k (f i)) →
  ∀ ε > 0, ∃ (U : P.AuxNs5284 f) (B : ℝ), ∀ d, ∃ C : ℝ, P.numberFieldFinrankAlgHomDef_32 m k U d ε fun L => B * (L / d) + C

end aux_sym_5167.aux_sym_311
