module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly5
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs2128
open NumberField IsDedekindDomain Module

def auxDef_855 : Prop := ∀ (F E K : Type) [Field F] [Field E] [Field K] [Algebra F E] (f : E →+* K)
  (O : ValuationSubring K) (δ : ℕ), FiniteDimensional F E → finrank F E ≤ δ → ∀ y : E, y ≠ 0 →
  ∃ k : ℕ, 0 < k ∧ k ≤ δ ∧ ∃ c : F, c ≠ 0 ∧ O.valuation (f y) ^ k = O.valuation (f (algebraMap F E c))

def numberFieldMvpolyAlgHomDef_6 : Prop := ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] (n : ℕ)
  (u : Fin n → K') (w' : HeightOneSpectrum (𝓞 L')) (O : ValuationSubring K'),
  numberFieldMvpolyCoeffDef_3 w' u O →
  (∀ q : L', q ≠ 0 → w'.valuation L' q < 1 → ∀ x ∈ O, x⁻¹ ∉ O → ∃ k : ℕ, x ^ k * (algebraMap L' K' q)⁻¹ ∈ O) →
  ∀ P : MvPolynomial (Fin n) L', P ≠ 0 → ∃ d, P.coeff d ≠ 0 ∧
    O.valuation (MvPolynomial.aeval u P) = O.valuation (algebraMap L' K' (P.coeff d))

def AuxNs3424 : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (O : ValuationSubring E) (s : E)
  (ε ϖ : F) (e : ℕ), s ^ e = algebraMap F E ε → O.valuation (algebraMap F E ε) = 1 → O.valuation (e : E) = 1 →
  O.valuation (algebraMap F E ϖ) < 1 →
  (∀ c : F, O.valuation (algebraMap F E c) < 1 → O.valuation (algebraMap F E c) ≤ O.valuation (algebraMap F E ϖ)) →
  (∀ y : E, y ≠ 0 → ∃ n : ℕ, O.valuation (algebraMap F E ϖ) ^ n < O.valuation y) →
  ∀ h : Polynomial F, Polynomial.aeval s h ≠ 0 → ∃ c : F, O.valuation (Polynomial.aeval s h) = O.valuation (algebraMap F E c)

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs2128
