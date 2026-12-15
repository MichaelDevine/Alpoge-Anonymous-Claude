module
public import Proofs.ArtinGalois.CorollariesCoprimeAbsNe

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsNs198.CoreArithmeticNs3806

open AbcStatement Corollaries IsDedekindDomain NumberField Real Module

def InjStruct46 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a b x y : K) (t : Fin 4 → K), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b → Corollaries.IsWittSubspaceEqZeroPred16 a x y t → Function.Injective t

def IsWittSubspaceEqPred1404 : Prop := Corollaries.AbelianHeightsStruct126 → InjStruct46

def PrimeSpectrumInjSumStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (t : Fin 4 → F), Function.Injective t →
    ∀ (v : HeightOneSpectrum (𝓞 F)) (j k : Fin 4), j ≠ k →
      ∀ q ∈ [(t 0 - t 1) * (t 2 - t 3), (t 0 - t 2) * (t 3 - t 1), (t 0 - t 3) * (t 1 - t 2)],
        (∑ i, min (Corollaries.valPrimeSpectrumDef_6 v (t (i + 1) - t (i + 2))) (Corollaries.valPrimeSpectrumDef_6 v (t (i + 3) - t (i + 2))) ≤
          Corollaries.valPrimeSpectrumDef_6 v q + 2 * Corollaries.valPrimeSpectrumDef_6 v (t j - t k)) ∧
        ∑ i, min (Corollaries.valPrimeSpectrumDef_6 v (t (i + 1) - t (i + 2))) (Corollaries.valPrimeSpectrumDef_6 v (t (i + 3) - t (i + 2))) ≤
          2 * Corollaries.valPrimeSpectrumDef_6 v q

def PrimeSpectrumInjStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : F) (t : Fin 4 → F), y ^ 2 = x ^ 3 + a * x + b →
    Corollaries.IsWittSubspaceEqZeroPred16 a x y t → Function.Injective t → ∀ v : HeightOneSpectrum (𝓞 F),
      (a ≠ 0 → ∃ q ∈ [(t 0 - t 1) * (t 2 - t 3), (t 0 - t 2) * (t 3 - t 1)],
        2 * Corollaries.valPrimeSpectrumDef_6 v q ≤ Corollaries.valPrimeSpectrumDef_6 v (48 * a)) ∧
      (b ≠ 0 → ∃ q ∈ [(t 0 - t 1) * (t 2 - t 3), (t 0 - t 2) * (t 3 - t 1)],
        3 * Corollaries.valPrimeSpectrumDef_6 v q ≤ Corollaries.valPrimeSpectrumDef_6 v (1728 * b)) ∧
      (x ≠ 0 → ∃ j k : Fin 4, j ≠ k ∧ 2 * Corollaries.valPrimeSpectrumDef_6 v (t j - t k) ≤ Corollaries.valPrimeSpectrumDef_6 v (48 * x))

def IsWittSubspaceEqPred1022 : Prop := Corollaries.AbelianHeightsStruct126 → PrimeSpectrumInjStruct

def PrimeSpectrumPadicValPrimeStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)), ∃ p : ℕ, p.Prime ∧
    0 < Corollaries.valPrimeSpectrumDef_6 v (p : F) ∧
      ∀ z : ℤ, z ≠ 0 → Corollaries.valPrimeSpectrumDef_6 v (z : F) = padicValInt p z * Corollaries.valPrimeSpectrumDef_6 v (p : F)

def IsWittSubspaceEqPred1254 : Prop :=
  InjStruct46 → PrimeSpectrumInjSumStruct → PrimeSpectrumInjStruct → PrimeSpectrumPadicValPrimeStruct → Corollaries.PrimeSpectrumCoprimeSumStruct

end Arithmetic2.AbelianHeightsNs198.CoreArithmeticNs3806
