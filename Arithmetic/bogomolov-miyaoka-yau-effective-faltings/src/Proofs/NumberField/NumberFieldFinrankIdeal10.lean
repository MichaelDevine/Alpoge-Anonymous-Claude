import Proofs.Scheme.SchemeNumberFieldPlace8

noncomputable section

namespace aux_sym_5167.AuxNs6225

open CategoryTheory Module NumberField IsDedekindDomain AuxNs2369

variable {F : Type} [Field F] [NumberField F] (C : AuxNs2369 F)

def aux_sym_5639 (m : ℕ) : Set ℝ := {h | ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (C' : AuxNs2369 E)
  (p : C'.X ⟶ C.X), schemeAlgHomDef p → auxDef_6386 C' m (finrank F E * h)}

def aux_sym_327 (m : ℕ) : ℝ := sInf (aux_sym_5639 C m)

def numberFieldDef_165 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F) (m : ℕ), 2 ≤ C.aux_sym_2928 → 0 < m →
  (aux_sym_5639 C m).Nonempty ∧ BddBelow (aux_sym_5639 C m)

def numberFieldFinrankIdealDef_4 : Prop := ∀ (g d m : ℕ) (ε : ℝ), 2 ≤ g → 2 ≤ m → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (C : AuxNs2369 F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℕ), finrank ℚ F ≤ d →
  C.aux_sym_2928 = g → C.finsetDef_191 S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ ν, schemeDef_136 C (l.valuation F).valuationSubring ν ∧ 3 * ν ≤ r l) →
    aux_sym_327 C m - aux_sym_327 C 1 ≤ m * (m - 1) / 2 * (∑ l ∈ S, (r l + ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A

end aux_sym_5167.AuxNs6225
