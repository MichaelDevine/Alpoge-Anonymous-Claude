import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.Core

open NumberField IsDedekindDomain MvPolynomial

noncomputable section

variable {F : Type*} [Field F] [NumberField F]

abbrev primeSpectrumPrimeSpectrumDef_4 (w : HeightOneSpectrum (𝓞 F)) (x : F) : ℝ := NumberField.HeightOneSpectrum.adicAbv F w x

def primeSpectrumDef_30 (y q : Fin 5 → F) : Fin 11 → F :=
  ![1, y 0, y 1, y 2, y 3, y 4, q 0, q 1, q 2, q 3, q 4]

def WittSubspaceNs48 (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F) (T : ℕ) : Prop :=
  (∀ i, w.valuation F (y i) ≤ 1) ∧ (∀ i, w.valuation F (q i) ≤ 1) ∧
    primeSpectrumPrimeSpectrumDef_4 w (q 0 - y 0) < 1 ∧
    ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      primeSpectrumPrimeSpectrumDef_4 w ((T.factorial : F) * (q i - ∑ j ∈ Finset.range T,
          aeval y ((D ℤ)^[j] (X i)) * (q 0 - y 0) ^ j / (j.factorial : F))) ≤
        primeSpectrumPrimeSpectrumDef_4 w (q 0 - y 0) ^ T

def MatrixLinearNs1300 (y : Fin 5 → F) (M : ℕ) : Prop :=
  ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ G.totalDegree ≤ M ∧
    ∀ j : ℕ, aeval y ((D ℚ)^[j] (aeval (![X 0, X i] : Fin 2 → LinearRecurrenceStruct16 ℚ) G)) = 0

def abelianHeightsDef_240 (K : ℕ) : ℕ := K ^ (50000 ^ 11)

def Core : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), CoreArithmeticNs3170 y → CoreArithmeticNs3170 q → q 0 - y 0 ≠ 0 →
    ∀ K : ℕ, 1024 ≤ K →
      affineHeight (y 0) ≤ (abelianHeightsDef_240 K : ℝ) ∨ MatrixLinearNs1300 y (abelianHeightsDef_240 K) ∨
        ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ w ∈ S, ∀ T ≤ abelianHeightsDef_240 K, WittSubspaceNs48 w y q T) →
          ∑ w ∈ S, Real.log (primeSpectrumPrimeSpectrumDef_4 w (q 0 - y 0))⁻¹ / (Module.finrank ℚ F : ℝ) ≤
            Height.logHeight (primeSpectrumDef_30 y q) / (Module.finrank ℚ F : ℝ) / (K : ℝ) + (abelianHeightsDef_240 K : ℝ)

end

end AbelianHeightsNs446.Core
