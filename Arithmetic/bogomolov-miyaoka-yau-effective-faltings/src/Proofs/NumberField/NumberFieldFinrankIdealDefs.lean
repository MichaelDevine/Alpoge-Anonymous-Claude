import Proofs.Scheme.SchemeNumberFieldKaehler6

noncomputable section

namespace aux_sym_5167.AuxNs6225

open Module NumberField IsDedekindDomain AuxNs2369

structure AuxNs377 {F : Type} [Field F] [NumberField F] (C : AuxNs2369 F) (g : ℕ) (ε A : ℝ) : Prop where
  nodal : aux_sym_327 C 2 - aux_sym_327 C 1 ≤ (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| +
    (1 + ε) * ∑ᶠ l, aux_sym_4185 C l * Real.log (Ideal.absNorm l.asIdeal) + A
  aux_sym_8070 : aux_sym_327 C 2 - aux_sym_327 C 1 ≤ (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : aux_decl_114 C l ≠ 0), (auxDef_7554 C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + A
  aux_sym_4823 : AuxNs4227 C ((4 * g + 2 + ε) * (Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : aux_decl_114 C l ≠ 0), Real.log (Ideal.absNorm l.asIdeal)) + A)
  aux_sym_9133 : AuxNs4227 C ((4 * g + 2 + ε) * Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : aux_decl_114 C l ≠ 0), ((2 * g + 1) / (g - 1) * auxDef_7554 C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + A)

def AuxNs2938 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d n : ℕ) (F : Type) [Field F] [NumberField F]
  (C : AuxNs2369 F), 2 ≤ g → finrank ℚ F ≤ d → C.aux_sym_2928 = g → AuxNs377 C g (1 / (n + 1)) (A (g, d, n))

def numberFieldFinrankIdealDef_11 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d n : ℕ) (F : Type) [Field F] [NumberField F]
  (C : AuxNs2369 F) (e : ℝ), 2 ≤ g → finrank ℚ F ≤ d → C.aux_sym_2928 = g → e = (Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : aux_decl_114 C l ≠ 0), Real.log (Ideal.absNorm l.asIdeal)) / (n + 1) + A (g, d, n) →
      AuxNs4227 C ((2 * g + 1) / (g - 1) * (aux_sym_327 C 2 - aux_sym_327 C 1) + e) ∧
        4 * (g - 1) * aux_sym_327 C 1 ≤ g * (aux_sym_327 C 2 - aux_sym_327 C 1) + e

def numberFieldFinrankIdealDef_44 : Prop := ∃ A : ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d m : ℕ) (F : Type) [Field F] [NumberField F]
  (C : AuxNs2369 F), 2 ≤ g → finrank ℚ F ≤ d → C.aux_sym_2928 = g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  (∀ l, aux_decl_114 C l ≠ 0 → schemeDef_211 C (l.valuation F).valuationSubring m) →
    ∑ᶠ (l) (_ : aux_decl_114 C l ≠ 0), Real.log (Ideal.absNorm l.asIdeal) ≤ A (g, d) * (Real.log |(discr F : ℝ)| + 1)

end aux_sym_5167.AuxNs6225
