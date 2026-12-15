module
public import Proofs.WittSubspace.CoreArithmeticNs3806InjStruct46

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsNs198.CoreArithmeticNs3806

open AbcStatement Corollaries IsDedekindDomain NumberField Real Module

def PrimeSpectrumPrimeValStruct36 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)), y ^ 2 = x ^ 3 + a * x + b → Corollaries.IsWittSubspaceEqZeroPred16 (a : F) x y t →
    p.Prime → 5 ≤ p → v.valuation F (p : F) < 1 →
      (∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k → 0 < Corollaries.valPrimeSpectrumDef_6 v (t i - t j) →
        0 < Corollaries.valPrimeSpectrumDef_6 v (t j - t k) → (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) ∧
      (∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        0 < Corollaries.valPrimeSpectrumDef_6 v (t i - t j) → 0 < Corollaries.valPrimeSpectrumDef_6 v (t k - t l) →
          (p : ℤ) ∣ y ∧ (p : ℤ) ∣ a + 3 * x ^ 2)

def IsArtinGaloisEqPred1438 : Prop := Corollaries.AbelianHeightsStruct126 → PrimeSpectrumPrimeValStruct36

def IsPrimeDvdPred2 : Prop :=
  ∀ (a b x y : ℤ) (p : ℕ), p.Prime → y ^ 2 = x ^ 3 + a * x + b →
    ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) ∨ ((p : ℤ) ∣ y ∧ (p : ℤ) ∣ a + 3 * x ^ 2) →
      (p : ℤ) ^ 2 ∣ 4 * a ^ 3 + 27 * b ^ 2

def PrimeSpectrumPrimeValStruct18 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)), y ^ 2 = x ^ 3 + a * x + b → Corollaries.IsWittSubspaceEqZeroPred16 (a : F) x y t →
    p.Prime → 5 ≤ p → v.valuation F (p : F) < 1 → (p : ℤ) ∣ 4 * a ^ 3 + 27 * b ^ 2 →
    ¬ (p : ℤ) ^ 2 ∣ 4 * a ^ 3 + 27 * b ^ 2 →
      ∃ j k : Fin 4, j ≠ k ∧ 2 * Corollaries.valPrimeSpectrumDef_6 v (t j - t k) = Corollaries.valPrimeSpectrumDef_6 v (p : F) ∧
        ∀ j' k' : Fin 4, j' ≠ k' → ¬ (j' = j ∧ k' = k) → ¬ (j' = k ∧ k' = j) →
          Corollaries.valPrimeSpectrumDef_6 v (t j' - t k') = 0

def IsArtinGaloisEqPred748 : Prop :=
  Corollaries.AbelianHeightsStruct126 → InjStruct46 → PrimeSpectrumPrimeValStruct36 → IsPrimeDvdPred2 → PrimeSpectrumPadicValPrimeStruct →
    PrimeSpectrumPrimeValStruct18

def AbelianHeightsNs330 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (p : ℕ), p.Prime →
    v.valuation F (p : F) < 1 →
      Corollaries.valPrimeSpectrumDef_6 v (p : F) =
        v.asIdeal.ramificationIdx ℤ

def PrimeSpectrumGaloisIdealStruct4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (v : HeightOneSpectrum (𝓞 F)) (p : ℕ),
    p.Prime → v.valuation F (p : F) < 1 →
      v.asIdeal.ramificationIdx ℤ ≤
        Nat.card {σ : F ≃ₐ[ℚ] F // ∀ z : 𝓞 F, v.valuation F (σ (z : F) - z) < 1}

def PrimeSpectrumPrimeValStruct38 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)) (j k : Fin 4), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b → Corollaries.IsWittSubspaceEqZeroPred16 (a : F) x y t →
    IntermediateField.adjoin ℚ (Set.range t) = ⊤ → p.Prime → v.valuation F (p : F) < 1 → j ≠ k →
    (∀ j' k' : Fin 4, j' ≠ k' → ¬ (j' = j ∧ k' = k) → ¬ (j' = k ∧ k' = j) →
      Corollaries.valPrimeSpectrumDef_6 v (t j' - t k') = 0) →
      Corollaries.valPrimeSpectrumDef_6 v (p : F) ≤ 2

def IsArtinGaloisEqPred442 : Prop :=
  Corollaries.AbelianHeightsStruct126 → AbelianHeightsNs330 → PrimeSpectrumGaloisIdealStruct4 → PrimeSpectrumPrimeValStruct38

def IsArtinGaloisEqPred2164 : Prop :=
  Corollaries.AbelianHeightsStruct126 → InjStruct46 → PrimeSpectrumPrimeValStruct18 → PrimeSpectrumPrimeValStruct38 → Corollaries.PrimeSpectrumPrimeValStruct32

end Arithmetic2.AbelianHeightsNs198.CoreArithmeticNs3806
