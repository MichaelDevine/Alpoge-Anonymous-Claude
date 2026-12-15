module
public import Proofs.AbelianHeights.AbelianHeightsNs152PrimeSpectrumFin

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsNs152

open NumberField IsDedekindDomain Real Module AbcStatement Height

open scoped Classical

def PrimeSpectrumValStruct10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F), x ≠ 0 →
    (v.valuation F x ≤ 1 ↔ 0 ≤ valPrimeSpectrumDef_6 v x) ∧ (v.valuation F x = 1 ↔ valPrimeSpectrumDef_6 v x = 0) ∧
      (v.valuation F x < 1 ↔ 0 < valPrimeSpectrumDef_6 v x)

def ArtinGaloisStruct316 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F), x ≠ 0 → y ≠ 0 →
    valPrimeSpectrumDef_6 v (x * y) = valPrimeSpectrumDef_6 v x + valPrimeSpectrumDef_6 v y

def PrimeSpectrumStruct4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F), x ≠ 0 → y ≠ 0 →
    x ≠ y → min (valPrimeSpectrumDef_6 v x) (valPrimeSpectrumDef_6 v y) ≤ valPrimeSpectrumDef_6 v (x - y) ∧
      (valPrimeSpectrumDef_6 v x ≠ valPrimeSpectrumDef_6 v y → valPrimeSpectrumDef_6 v (x - y) = min (valPrimeSpectrumDef_6 v x) (valPrimeSpectrumDef_6 v y))

def PrimeSpectrumValStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F),
    IntegralAt v W → v.valuation F W.c₄ ≤ 1 ∧ v.valuation F W.c₆ ≤ 1 ∧ v.valuation F W.Δ ≤ 1

def AbelianHeightsStruct70 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
    W.j / 1728 = W.c₄ ^ 3 / (1728 * W.Δ) ∧ W.j / 1728 - 1 = W.c₆ ^ 2 / (1728 * W.Δ)

def PrimeSpectrumValStruct8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    [W.IsElliptic], ArtinGaloisNs3078 v W → v.valuation F (6 : F) = 1 → W.j ≠ 0 → W.j ≠ 1728 →
      valPrimeSpectrumDef_4 (1 / 3) (1 / 2) 0 v (W.j / 1728) = 0

def PrimeSpectrumFinrankValStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), (if v.valuation F (6 : F) < 1 then 1 else 0) * logNorm v) ≤
      finrank ℚ F * log 6

def PrimeSpectrumAbsStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
    {v : HeightOneSpectrum (𝓞 F) | ¬ ArtinGaloisNs3078 v W}.Finite

def AbelianHeightsStruct60 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
    W.j ≠ 0 → W.j ≠ 1728 → primeSpectrumFinrankSumDef_4 (1 / 3) (1 / 2) 0 (W.j / 1728) ≤ primeSpectrumIdealNormIdealDef_4 W + log 6

def AbelianHeightsStruct94 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F), ht y ≤ ht (y / 1728) + log 1728

def IsAbelianHeightsEqPred1068 : Prop :=
  PrimeSpectrumValStruct10 → ArtinGaloisStruct316 → PrimeSpectrumValStruct → AbelianHeightsStruct70 → PrimeSpectrumValStruct8

def IsAbelianHeightsEqPred466 : Prop := PrimeSpectrumValStruct10 → PrimeSpectrumLogHeightSumStruct4 → LogHeightFinrankStruct2 → PrimeSpectrumFinrankValStruct

def IsAbelianHeightsEqPred726 : Prop :=
  PrimeSpectrumValStruct10 → PrimeSpectrumAbsStruct6 → PrimeSpectrumAbsStruct

def IsAbelianHeightsEqPred1006 : Prop :=
  PrimeSpectrumValStruct10 → PrimeSpectrumAbsStruct6 → PrimeSpectrumValStruct8 → PrimeSpectrumFinrankValStruct → PrimeSpectrumAbsStruct → AbelianHeightsStruct60

def IsAbelianHeightsEqPred842 : Prop := LogHeightFinrankStruct2 → AbelianHeightsStruct94

def IsAbelianHeightsEqPred918 : Prop :=
  AbelianHeightsStruct60 → AbelianHeightsStruct94 → LogHeightFinrankStruct2 → IsDiscrFinrankAbsExistsPred12 → IsDiscrFinrankAbsExistsPred2

def IsAbelianHeightsEqPred814 : Prop :=
  AbelianHeightsStruct60 → AbelianHeightsStruct94 → LogHeightFinrankStruct2 → IsDiscrFinrankAbsExistsPred10 → IsDiscrFinrankAbsExistsPred32

end Arithmetic2.AbelianHeightsNs152
