import Proofs.NumberField.NumberFieldMvpolyPoly113
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank26

section

namespace aux_sym_4781.aux_sym_2335.AuxStruct14
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038 _root_.aux_sym_4157 aux_sym_5167.AuxNs105.AuxNs3439.AuxNs219 aux_sym_2335.AuxNs6373

def fiveExponentialsConstantInternal (d g : ℕ) : ℕ := aux_sym_8097 5 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)

def CountsFiveExponentials2 : Prop := finrankPrimeDef_4 fiveExponentialsConstantInternal ∧
  finrankDef_57 fiveExponentialsConstantInternal ∧ finrankDef_14 fiveExponentialsConstantInternal ∧ finrankDef_74 fiveExponentialsConstantInternal ∧
      numberFieldFinrankCardDef fun d l g => fiveExponentialsConstantInternal ((d + 1) * l) g

def auxDef_9616 (n c g : ℕ) : ℕ := aux_sym_8097 4 (10 ^ 7 * (2 ^ (n + 4) ^ 4 * (c + g + 1)) ^ 6)

def AuxNs4044 : Prop :=
  AuxNs5706 → mvpolyCardDef_2 → mvpolyPolyComplexDef_18 → mvpolyExpFinsetDef_4 →
      AuxNs6373.complexNormExpDef_21 auxDef_9616

def AuxNs4046 : Prop := (∀ d g, auxDef_14010 (AuxNs6373.auxDef_2054 AuxNs6373.auxDef_7172
    auxDef_9616) d g ≤
  fiveExponentialsConstantInternal d g) ∧ ∀ d l g, finsetSumDef_47 fiveExponentialsConstantInternal d l g ≤ fiveExponentialsConstantInternal ((d + 1) * l) g

end aux_sym_4781.aux_sym_2335.AuxStruct14
