import Proofs.Scheme.SchemeNumberFieldKaehler8

namespace aux_sym_5167.AuxNs6225

open NumberField IsDedekindDomain

def auxDef_4635 : Prop := ∃ (C : AuxNs2369 ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.aux_sym_2928 ∧
  schemeLocalRingFinsetDef C (l.valuation ℚ).valuationSubring (1 / 2) ∧ ¬schemeDef_136 C (l.valuation ℚ).valuationSubring 0 ∧
    ¬C.schemeDef_3 (l.valuation ℚ).valuationSubring

end aux_sym_5167.AuxNs6225
