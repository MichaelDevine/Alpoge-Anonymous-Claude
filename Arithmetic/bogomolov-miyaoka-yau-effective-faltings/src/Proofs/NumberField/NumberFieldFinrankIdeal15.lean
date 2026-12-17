import Proofs.Scheme.SchemeNumberFieldKaehler8
import Proofs.NumberField.NumberFieldFinrankIdeal14

noncomputable section

namespace aux_sym_5167.AuxNs6225

open Module NumberField IsDedekindDomain AuxNs2369

variable {F : Type} [Field F] [NumberField F] (C : AuxNs2369 F) (l : HeightOneSpectrum (𝓞 F))

def auxDef_7554 : ℝ :=
  sInf (insert (2 * C.aux_sym_2928 - 2 : ℝ) (aux_sym_2102 C.aux_sym_2928 '' {s | schemeLocalRingFinsetDef C (l.valuation F).valuationSubring s}))

def numberFieldDef_216 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F) (l : HeightOneSpectrum (𝓞 F)),
  2 ≤ C.aux_sym_2928 → 0 ≤ auxDef_7554 C l ∧ auxDef_7554 C l ≤ aux_sym_4185 C l ∧
    ∀ s, schemeLocalRingFinsetDef C (l.valuation F).valuationSubring s → auxDef_7554 C l ≤ aux_sym_2102 C.aux_sym_2928 s

def numberFieldFinrankIdealDef_9 : Prop := ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (C : AuxNs2369 F), finrank ℚ F ≤ d → C.aux_sym_2928 = g → aux_sym_327 C 2 - aux_sym_327 C 1 ≤ (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : aux_decl_114 C l ≠ 0), (auxDef_7554 C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + A

end aux_sym_5167.AuxNs6225
