module
public import Proofs.AbelianHeights.MatrixLinearNs1572DefsPrimeSpectrumPrime

@[expose] public section

noncomputable section

namespace Corollaries.MatrixLinearNs1572

open NumberField IsDedekindDomain Module Polynomial AbcStatement

def abelianHeightsDef_716 {F : Type} [Field F] (A B : F[X]) (z w : F) : F := z * A.eval w + B.eval w

def IsAbelianHeightsEqPred368 : Prop := IsSeparableExistsPred4 → IsCoprimeSeparableNatDegExistsPred → IsEuclidNcardExistsPred6

open scoped Classical in
def PrimeSpectrumCoeffValStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (M : ℕ) (p : Fin M → F) (A B : F[X])
      (v : HeightOneSpectrum (𝓞 F)) (z : F),
    (∀ ρ ∈ artinGaloisDef_966 τ p, v.valuation F ρ ≤ 1) →
    (∀ ρ ∈ artinGaloisDef_966 τ p, ∀ ρ' ∈ artinGaloisDef_966 τ p, ρ ≠ ρ' → v.valuation F (ρ - ρ') = 1) →
    (∀ k, v.valuation F (A.coeff k) ≤ 1) → (∀ k, v.valuation F (B.coeff k) ≤ 1) →
    (∀ i, abelianHeightsDef_716 A B (p i) (τ (p i)) = 0) →
    (∀ i, ∃ q : ℚ, (z - p i) * τ (z - p i) = (q : F) ^ 2) →
    z ∉ artinGaloisDef_966 τ p → abelianHeightsDef_716 A B z (τ z) ≠ 0 →
    (1 < v.valuation F z ∨ ∃ ρ ∈ artinGaloisDef_966 τ p, v.valuation F (z - ρ) < 1) →
    (1 : ℝ) ≤ (if 1 < v.valuation F z then 1 else 0) + (if 1 < v.valuation F (τ z) then 1 else 0) +
      ((∑ i, (primeSpectrumValPrimeSpectrumDef v (z - p i) : ℝ)) + primeSpectrumValPrimeSpectrumDef v (abelianHeightsDef_716 A B z (τ z))) / 2 +
      ∑ ρ ∈ artinGaloisDef_966 τ p \ Finset.univ.image p, (if v.valuation F (z - ρ) < 1 then 1 else 0)

open scoped Classical in
def FinrankSumStruct10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F,
    τ ≠ AlgEquiv.refl → ∀ (M : ℕ) (p : Fin M → F) (A B : F[X]),
      (∀ i, abelianHeightsDef_716 A B (p i) (τ (p i)) = 0) → ∃ C : ℝ, ∀ z : F,
        (∀ i, ∃ q : ℚ, (z - p i) * τ (z - p i) = (q : F) ^ 2) → z ∉ artinGaloisDef_966 τ p →
          abelianHeightsDef_716 A B z (τ z) ≠ 0 →
          IsPrimeSpectrumIdealNormIdealLtPred4 (mvpolyPolyProdDef_50 p) z ≤ ht z + ht (τ z) +
            ((∑ i, ht (z - p i)) + ht (abelianHeightsDef_716 A B z (τ z))) / 2 +
              ∑ ρ ∈ artinGaloisDef_966 τ p \ Finset.univ.image p, ht (z - ρ) + C

def IsAbelianHeightsEqPred1018 : Prop :=
  PrimeSpectrumCoeffValStruct → AbelianHeightsStruct102 → AbelianHeightsStruct10 → ArtinGaloisStruct444 → FinrankSeparableCardStruct →
    FinrankSumStruct10

def NatDegStruct10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (A B : F[X]) (n : ℕ), A.natDegree ≤ n →
    B.natDegree ≤ n → ∃ c : ℝ, ∀ z w : F, ht (abelianHeightsDef_716 A B z w) ≤ ht z + n * ht w + c

open scoped Classical in
def FinrankInjNatDegStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F,
    τ ≠ AlgEquiv.refl → ∀ T : Set F, IsArtinGaloisExistsPred124 τ T →
      ∀ (M n : ℕ) (p : Fin M → F) (A B : F[X]), Function.Injective p → (∀ i, p i ∈ T) →
        n + 8 ≤ M → A.natDegree ≤ n → B.natDegree ≤ n →
          (∀ i, abelianHeightsDef_716 A B (p i) (τ (p i)) = 0) → ∃ C : ℝ, ∀ z ∈ T,
            z ∉ artinGaloisDef_966 τ p → abelianHeightsDef_716 A B z (τ z) ≠ 0 → ht z ≤ C

def IsAbelianHeightsEqPred580 : Prop :=
  FinrankStruct80 → FinrankSumStruct10 → NatDegStruct10 → FinrankSeparableCardStruct → ArtinGaloisStruct172 →
    LogStruct28 → ArtinGaloisStruct662 → FinrankInjNatDegStruct

def NatDegStruct4 : Prop :=
  ∀ (K : Type) [Field K] (M n : ℕ) (matrix_linear_nonempty_lem_12 : Fin M → K × K), M < 2 * (n + 1) →
    ∃ A B : K[X], (A ≠ 0 ∨ B ≠ 0) ∧ A.natDegree ≤ n ∧ B.natDegree ≤ n ∧
      ∀ i, abelianHeightsDef_716 A B (matrix_linear_nonempty_lem_12 i).1 (matrix_linear_nonempty_lem_12 i).2 = 0

def FinrankCoprimeAbsStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F,
    τ ≠ AlgEquiv.refl → ∀ T : Set F, IsArtinGaloisExistsPred124 τ T → T.Infinite →
      ∃ A B : F[X], A ≠ 0 ∧ IsCoprime A B ∧ {z ∈ T | abelianHeightsDef_716 A B z (τ z) = 0}.Infinite

def IsAbelianHeightsEqPred608 : Prop :=
  NatDegStruct4 → FinrankInjNatDegStruct → FinrankCoprimeAbsStruct

def CoprimeNatDegStruct : Prop :=
  ∀ (K : Type) [Field K] (A B : K[X]) (n : ℕ), IsCoprime A B → 1 ≤ n →
    max A.natDegree B.natDegree = n → ∃ u v : K[X], u * A + v * B = 1 ∧
      u.natDegree ≤ n - 1 ∧ v.natDegree ≤ n - 1

def CoprimeNatDegStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (A B : F[X]), IsCoprime A B → ∃ c : ℝ, ∀ w : F,
    A.eval w ≠ 0 → (max A.natDegree B.natDegree : ℕ) * ht w ≤ ht (B.eval w / A.eval w) + c

def IsAbelianHeightsEqPred438 : Prop := CoprimeNatDegStruct → CoprimeNatDegStruct2

def CoprimeNatDegAbsStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (T : Set F) (A B : F[X]), A ≠ 0 →
    IsCoprime A B → {z ∈ T | abelianHeightsDef_716 A B z (τ z) = 0}.Infinite →
      A.natDegree ≤ 1 ∧ B.natDegree ≤ 1

def IsAbelianHeightsEqPred1122 : Prop := CoprimeNatDegStruct2 → ArtinGaloisStruct172 → CoprimeNatDegAbsStruct

def IsAbsExistsPred36 : Prop :=
  ∀ (S : Set ℂ) (a b α β γ δ : ℂ), a ≠ 0 → (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 ∨ δ ≠ 0) →
    {z ∈ S | α * (a * z + b) * starRingEnd ℂ (a * z + b) + β * (a * z + b) +
      γ * starRingEnd ℂ (a * z + b) + δ = 0}.Infinite →
      (∃ a' b' c' : ℝ, (a' ≠ 0 ∨ b' ≠ 0) ∧ (S ∩ absDef_524 a' b' c').Infinite) ∨
        ∃ (c : ℂ) (r : ℝ), 0 < r ∧ (S ∩ Metric.sphere c r).Infinite

def IsAbelianHeightsExistsPred150 : Prop :=
  ∀ S : Set ℂ, IsNormExistsPred32 S → S.Infinite →
    (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (S ∩ absDef_524 a b c).Infinite) ∨
      ∃ (c : ℂ) (r : ℝ), 0 < r ∧ (S ∩ Metric.sphere c r).Infinite

def IsAbelianHeightsEqPred1128 : Prop :=
  DyadicSignedPlaquetteExpansion → FinrankCoprimeAbsStruct → CoprimeNatDegAbsStruct → IsAbsExistsPred36 →
    IsAbelianHeightsExistsPred150

def IsAbelianHeightsEqPred830 : Prop := IsAbelianHeightsExistsPred150 → IsEuclidExistsPred4

end Corollaries.MatrixLinearNs1572
