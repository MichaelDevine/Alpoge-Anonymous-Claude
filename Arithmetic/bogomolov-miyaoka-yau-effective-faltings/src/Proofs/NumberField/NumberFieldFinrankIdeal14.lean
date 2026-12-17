import Proofs.NumberField.NumberFieldFinrankIdeal10

noncomputable section

namespace aux_sym_5167.AuxNs6225

open Module NumberField IsDedekindDomain AuxNs2369

variable {F : Type} [Field F] [NumberField F] (C : AuxNs2369 F) (l : HeightOneSpectrum (𝓞 F))

def aux_decl_114 : ℕ∞ := ⨅ (ν : ℕ) (_ : schemeDef_136 C (l.valuation F).valuationSubring ν), (ν : ℕ∞)

def aux_sym_4185 : ℕ := (min ((2 * C.aux_sym_2928 - 2 : ℕ) : ℕ∞) (3 * aux_decl_114 C l)).toNat

def numberFieldDef_9 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F), {l | aux_decl_114 C l ≠ 0}.Finite ∧
  ∀ l, aux_decl_114 C l = 0 ↔ C.schemeDef_3 (l.valuation F).valuationSubring

def AuxNs124 : Prop := ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (C : AuxNs2369 F), finrank ℚ F ≤ d → C.aux_sym_2928 = g → aux_sym_327 C 2 - aux_sym_327 C 1 ≤
    (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| + (1 + ε) * ∑ᶠ l, aux_sym_4185 C l * Real.log (Ideal.absNorm l.asIdeal) + A

end aux_sym_5167.AuxNs6225
