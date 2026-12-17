import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace70

noncomputable section
namespace aux_sym_5167.AuxNs2369
open aux_sym_7962 Module NumberField IsDedekindDomain
open scoped LaurentSeries

def numberFieldLaurentFinrankDef_4 (g r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (C : AuxNs2369 F) (x : C.AuxStruct13) (j : C.field →ₐ[F] F⸨X⸩) (S : Finset (HeightOneSpectrum (𝓞 F))),
  finrank ℚ F ≤ r → C.aux_sym_2928 = g → laurentAlgHomDef_15 x j → C.finsetDef_191 S → ∀ m : ℕ, 0 < m →
    FormsLe2 m (aux_sym_383 (regularOff_2 j) E) (m * finrank F E *
      (a * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + b * Real.log |(discr F : ℝ)| + B))

def aux_sym_6479 : Prop := (∀ n : ℕ, 0 < n → ∀ a < (1 : ℝ), ∀ b B, ¬ numberFieldLaurentFinrankDef_4 (2 * n + 1 - n.gcd 4) 1 a b B) ∧
  ∀ g r : ℕ, 2 ≤ g → 2 ≤ r → ∀ b < (1 : ℝ), ∀ a B, ¬ numberFieldLaurentFinrankDef_4 g r a b B

end aux_sym_5167.AuxNs2369
