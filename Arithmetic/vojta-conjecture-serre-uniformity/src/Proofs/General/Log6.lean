import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation22

namespace aux_sym_5167.aux_sym_10058
open aux_sym_4157

def logDef_151 : Prop := ∀ (P : aux_sym_4157.Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.prodDef_20 m k (f i)) →
  ∀ ε > 0, ∃ (U : P.AuxNs5284 f) (B : ℕ), ∀ d : ℕ,
    P.numberFieldFinrankAlgHomDef_32 m k U d ε fun L => B * ((1 + Real.log d) ^ B + L / d)

def auxDef_14136 : Prop := ∀ (P : aux_sym_4157.Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.prodDef_20 m k (f i)) →
  ∀ ε > 0, ∃ (U : P.AuxNs5284 f) (C : ℝ), ∀ d : ℕ, P.numberFieldFinrankAlgHomDef_32 m k U d ε fun L => C * (1 + L)

end aux_sym_5167.aux_sym_10058
