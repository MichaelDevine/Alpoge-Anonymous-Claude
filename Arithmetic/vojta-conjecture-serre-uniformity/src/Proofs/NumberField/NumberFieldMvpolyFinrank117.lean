import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly128

noncomputable section
namespace aux_sym_5167.AuxNs4750.AuxNs3829
open NumberField MvPolynomial Module AuxNs5932 IsDedekindDomain

def fieldTermInternal (K : Type) [Field K] [NumberField K] : ℝ :=
  Real.log |(discr K : ℝ)| / finrank ℚ K + (1 + Real.log (finrank ℚ K)) ^ 2 ^ 55

def numberFieldDef_31 : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* aux_sym_4014) (G : MvPolynomial (Fin 2) K) (H : ℝ),
  G.totalDegree ≤ δ → auxDef_9401 (map i G) → (∀ m, aux_sym_4157.ht (G.coeff m) ≤ H) → ∀ P : Fin 2 → K, eval P G = 0 → ∀ j,
    aux_sym_4157.ht (P j) ≤ (δ : ℝ) ^ 2 ^ 420 * (H + fieldTermInternal K)

def AuxNs1421 : Prop := ∀ (δ g n : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* aux_sym_4014) (G : MvPolynomial (Fin 2) K)
  (H : ℝ) (S : Finset (HeightOneSpectrum (𝓞 K))), G.totalDegree ≤ δ → auxDef_11957 (map i G) g n → 2 < 2 * g + n →
    (∀ m, aux_sym_4157.ht (G.coeff m) ≤ H) → ∀ P : Fin 2 → K, eval P G = 0 → (∀ v ∉ S, ∀ j, v.valuation K (P j) ≤ 1) → ∀ j,
      aux_sym_4157.ht (P j) ≤ (δ : ℝ) ^ 2 ^ 420 *
        (H + (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ K + fieldTermInternal K)

end aux_sym_5167.AuxNs4750.AuxNs3829
