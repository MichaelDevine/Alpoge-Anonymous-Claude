module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticPred94Part3

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

section Local

variable {L : Type} [Field L] [NumberField L]

noncomputable def primeSpectrumPrimeSpectrumDef_8 (p A : ℕ) (w : HeightOneSpectrum (𝓞 L)) (j₁ j₂ : L) : ℝ :=
  (A / p : ℝ) * (min 0 (valPrimeSpectrumDef_6 w j₁ : ℝ) + min 0 (valPrimeSpectrumDef_6 w j₂ : ℝ))

def PrimeSpectrumMatrixDetStruct (p A N : ℕ) (ρ j₁ j₂ : L) (w : HeightOneSpectrum (𝓞 L)) (g : ℝ) : Prop :=
  primeSpectrumPrimeSpectrumDef_8 p A w j₁ j₂ + N * g ≤ valPrimeSpectrumDef_6 w ρ

noncomputable def IsPrimeSpectrumIdealNormIdealEqZeroPred2 {F : Type} [Field F] [NumberField F] (M p : ℕ) (j : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : valPrimeSpectrumDef_6 v (6 * p : F) = 0 ∧
      ((0 < -valPrimeSpectrumDef_6 v j ∧ -valPrimeSpectrumDef_6 v j < M) ∨ (0 < valPrimeSpectrumDef_6 v j ∧ ¬ (3 : ℤ) ∣ valPrimeSpectrumDef_6 v j) ∨
        (0 < valPrimeSpectrumDef_6 v (j - 1728) ∧ ¬ (2 : ℤ) ∣ valPrimeSpectrumDef_6 v (j - 1728)))),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end Local

def PrimeSpectrumIdealNormIdealStruct22 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ρ j₁ j₂ : L) (p N A : ℕ)
    (g : HeightOneSpectrum (𝓞 L) → ℝ),
    p.Prime → 0 < N → A ≤ 10 ^ 8 * p * N → ρ ≠ 0 → (∀ w, 0 ≤ g w) →
    (∀ w, PrimeSpectrumMatrixDetStruct p A N ρ j₁ j₂ w (g w)) →
    (∀ σ : L →+* ℂ,
      log ‖σ ρ‖ ≤ 10 ^ 30 * N * (log⁺ ‖σ j₁‖ + log⁺ ‖σ j₂‖ + log p ^ 3)) →
      (∑ᶠ w, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
        2 * 10 ^ 30 * (ht j₁ + ht j₂ + log p ^ 3)

open Classical in
def WittSubspaceFactorsNs : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W₁ W₂ : WeierstrassCurve K) (σ₀ : K →+* ℂ) (p : ℕ)
    [Fact p.Prime], W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → 1000 ≤ p →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (_ : IsGalois K L) (ι : L →+* ℂ) (ζ : L) (W : Fin 2 → WeierstrassCurve K)
      (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point) (τ : Fin 2 → ℍ),
      W 0 = W₁ ∧ W 1 = W₂ ∧ IsPrimitiveRoot ζ p ∧ ι.comp (algebraMap K L) = σ₀ ∧
      (W₁ = W₂ → τ 0 = τ 1 ∧ ∀ v, (e 0 v).xRep 0 = (e 1 v).xRep 0) ∧
      (∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) ∧
      (∀ i, ∃ Λ : PeriodPair, IsAbelianHeightsEqPred336 ((W i).map (ι.comp (algebraMap K L))) Λ ∧
        (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v, v ≠ 0 →
          ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
            ι (algebraMap K L (W i).b₂) / 12) ∧
      (∀ (σ : L ≃ₐ[K] L) i (M : Matrix (Fin 2) (Fin 2) (ZMod p)),
        (∀ v, WeierstrassCurve.Affine.Point.map (W' := W i) (σ : L →ₐ[K] L) (e i v) =
          e i (M.mulVec v)) →
          σ ζ = ζ ^ M.det.val) ∧
      ∀ (t : ZMod p) (N A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → matrixZmodPrimeDef p)
        (n : ℕ)
        (m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → matrixZmodPrimeDef p)
        (R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ), ConvexMeasureNs256 t N A r b β n m R →
        ∀ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ.det = t → ∃ ρ : L, ι ρ = R ψ (τ 0) (τ 1) ∧
          (∀ w, primeSpectrumPrimeSpectrumDef_8 p A w (algebraMap K L (jInv W₁)) (algebraMap K L (jInv W₂)) ≤
            valPrimeSpectrumDef_6 w ρ) ∧
          ∀ σ : L →+* ℂ, ∃ (ψ' : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ₁ τ₂ : ℍ), ψ'.det = t ∧
            discrMatrixDef τ₁ = σ (algebraMap K L (jInv W₁)) ∧ discrMatrixDef τ₂ = σ (algebraMap K L (jInv W₂)) ∧
            σ ρ = R ψ' τ₁ τ₂

def PrimeStruct60 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (σ : F →+* ℂ) (p M : ℕ), W.Δ ≠ 0 →
    IsAbelianHeightsExistsPred54 W σ →
    p.Prime → 1000 ≤ p → 1 ≤ M → M ^ 2 ≤ p → ¬ IsMatrixZmodExistsPred4 W p →
      (p : ℝ) ^ (1 / 4 : ℝ) * IsPrimeSpectrumIdealNormIdealEqZeroPred2 M p (jInv W) ≤
        10 ^ 36 * (ht (jInv W) + log p ^ 3)

def IsAbelianHeightsEqPred252 : Prop := SchemesCurvesNs854 → PrimeStruct60

def IsAbelianHeightsEqPred944 : Prop := SchemesCurvesNs854 → DiscrFinrankPrimeStruct2 ∧ DiscrFinrankPrimeStruct6

def PrimeStruct44 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ c : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ c → IsAbelianHeightsNeZeroPred88 F κ c →
    ∀ (j : F) (p : ℕ), p.Prime →
      10 ^ 40 * (log p ^ 3 + 1) ≤ (1 - 5 * κ / 6) * (p : ℝ) ^ (1 / 4 : ℝ) →
      (p : ℝ) ^ (1 / 4 : ℝ) * IsPrimeSpectrumIdealNormIdealEqZeroPred2 ⌈8 / (1 - 5 * κ / 6)⌉₊ p j ≤
        10 ^ 36 * (ht j + log p ^ 3) →
        ht j + 1 ≤ 100 * (1 + c) * log p / (1 - 5 * κ / 6)

def IsPrimeSpectrumEqPred6 : Prop :=
  PrimeStruct44 → PrimeStruct60 → DiscrFinrankPrimeStruct2 → DiscrFinrankPrimeStruct10

def IsPrimeSpectrumLtPred {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (j : F) : Prop :=
  valPrimeSpectrumDef_6 v j < 0 ∨ (0 < valPrimeSpectrumDef_6 v j ∧ ¬ (3 : ℤ) ∣ valPrimeSpectrumDef_6 v j) ∨
    (0 < valPrimeSpectrumDef_6 v (j - 1728) ∧ ¬ (2 : ℤ) ∣ valPrimeSpectrumDef_6 v (j - 1728))

noncomputable def IsPrimeSpectrumIdealNormIdealEqZeroPred {F : Type} [Field F] [NumberField F] (M p : ℕ) (j₁ j₂ : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : valPrimeSpectrumDef_6 v (6 * p : F) = 0 ∧ -(M : ℤ) < valPrimeSpectrumDef_6 v j₁ ∧
      -(M : ℤ) < valPrimeSpectrumDef_6 v j₂ ∧ (IsPrimeSpectrumLtPred v j₁ ∨ IsPrimeSpectrumLtPred v j₂)),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def PrimeStruct100 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (p M : ℕ), W₁.Δ ≠ 0 →
    W₂.Δ ≠ 0 → IsAbelianHeightsEqZeroPred6 W₁ W₂ → p.Prime → 1000 ≤ p → 1 ≤ M → M ^ 2 ≤ p → IsCoreArithmeticPropPred94 W₁ W₂ p →
      (p : ℝ) ^ (1 / 4 : ℝ) * IsPrimeSpectrumIdealNormIdealEqZeroPred M p (jInv W₁) (jInv W₂) ≤
        10 ^ 36 * (ht (jInv W₁) + ht (jInv W₂) + log p ^ 3)

def IsAbelianHeightsEqPred654 : Prop := SchemesCurvesNs854 → PrimeStruct100

def PrimeStruct36 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ c : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ c → IsAbelianHeightsNeZeroPred88 F κ c →
    ∀ (j₁ j₂ : F) (p : ℕ), p.Prime →
      10 ^ 40 * (log p ^ 3 + 1) ≤ (1 - 5 * κ / 6) * (p : ℝ) ^ (1 / 4 : ℝ) →
      (p : ℝ) ^ (1 / 4 : ℝ) * IsPrimeSpectrumIdealNormIdealEqZeroPred ⌈8 / (1 - 5 * κ / 6)⌉₊ p j₁ j₂ ≤
        10 ^ 36 * (ht j₁ + ht j₂ + log p ^ 3) →
        ht j₁ + ht j₂ + 1 ≤ 200 * (1 + c) * log p / (1 - 5 * κ / 6)

end Corollaries
