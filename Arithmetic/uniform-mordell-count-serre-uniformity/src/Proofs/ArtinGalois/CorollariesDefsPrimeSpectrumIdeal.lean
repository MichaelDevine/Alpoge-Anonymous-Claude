module
public import Proofs.TensorLiouville.CorollariesEuclidExists

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Module Polynomial AbcStatement

section Defs

variable {F : Type} [Field F] [NumberField F]

def IsPrimeSpectrumIdealNormIdealLtPred8 (y : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F y),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def IsPrimeSpectrumIdealNormIdealLePred4 (y : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F y ≤ WithZero.exp (-2)),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def IsArtinGaloisExistsPred124 (τ : F ≃ₐ[ℚ] F) (T : Set F) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ∃ q : ℚ, (x - y) * τ (x - y) = (q : F) ^ 2

open scoped Classical in
def artinGaloisDef_966 (τ : F ≃ₐ[ℚ] F) {n : ℕ} (p : Fin n → F) : Finset F :=
  Finset.univ.image p ∪ Finset.univ.image (fun i => τ (p i))

open scoped Classical in
def mvpolyPolyProdDef_50 {n : ℕ} (p : Fin n → F) : ℚ[X] :=
  ∏ m ∈ Finset.univ.image (fun i => minpoly ℚ (p i)), m

def IsMvpolyPolyPropPred240 (τ : F ≃ₐ[ℚ] F) (T : Set F) (p : Fin 100 → F) (P : MvPolynomial (Fin 2) F) :
    Prop :=
  IsArtinGaloisExistsPred124 τ T ∧ Function.Injective p ∧ (∀ i, p i ∈ T) ∧
    ∀ i, MvPolynomial.eval ![p i, τ (p i)] P = 0

end Defs

def IsPrimeDvdPred24 (D m : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → ¬ (p : ℤ) ∣ D → (p : ℤ) ^ 2 ∣ m

def IsDiscrNeZeroPred (g : ℤ[X]) (J : ℕ) : Prop :=
  ∀ i < J, g.eval (i : ℤ) ≠ 0 ∧ IsPrimeDvdPred24 g.discr (g.eval (i : ℤ))

def prodDef_96 (J : ℕ) : ℚ[X] := ∏ i ∈ Finset.range J, (X - C (i : ℚ))

def ArtinGaloisStruct254 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F), y ≠ 0 → IsPrimeSpectrumIdealNormIdealLePred4 y ≤ ht y / 2

def ArtinGaloisStruct444 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F), IsPrimeSpectrumIdealNormIdealLtPred8 y ≤ ht y

def LogAbsStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℤ), n ≠ 0 →
    abelianHeightsDef_184 (n : F) ≤ Real.log |(n : ℝ)|

def LogStruct28 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x y : F), ht (x - y) ≤ ht x + ht y + Real.log 2

def LogStruct16 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), ht (n : F) ≤ Real.log (n + 1)

def ArtinGaloisStruct662 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), 0 ≤ ht x

def FinrankLogNormStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (φ : F →+* ℂ) (x : F), Real.log (max 1 ‖φ x‖) ≤ finrank ℚ F * ht x

def ArtinGaloisStruct172 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (x : F), ht (τ x) = ht x

def MvpolyPolyTotDegStruct12 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (P : MvPolynomial (Fin 2) F), ∃ C : ℝ, ∀ z w : F,
    ht (MvPolynomial.eval ![z, w] P) ≤ P.totalDegree * (ht z + ht w) + C

def PrimeSpectrumDiscrValStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (g : ℤ[X]) (x : F) (i : ℤ) (v : HeightOneSpectrum (𝓞 F)), g.Monic → aeval x g = 0 →
    g.eval i ≠ 0 → IsPrimeDvdPred24 g.discr (g.eval i) → v.valuation F (x - (i : F)) < 1 →
      v.valuation F (g.discr : F) = 1 → v.valuation F (x - (i : F)) ≤ WithZero.exp (-2)

def IsSeparableNatDegEqPred : Prop :=
  ∀ J : ℕ, (prodDef_96 J).Separable ∧ (prodDef_96 J).natDegree = J

def DiscrLogAbsStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (g : ℤ[X]) (x : F) (J : ℕ), g.Monic → g.discr ≠ 0 → aeval x g = 0 →
    IsDiscrNeZeroPred g J →
    IsPrimeSpectrumIdealNormIdealLtPred4 (prodDef_96 J) x ≤
      Real.log |(g.discr : ℝ)| + ∑ i ∈ Finset.range J, ht (x - (i : F)) / 2

def IsArtinGaloisEqPred160 : Prop :=
  ArtinGaloisStruct254 → LogAbsStruct → PrimeSpectrumDiscrValStruct → DiscrLogAbsStruct2

def IsDiscrFinrankLogExistsPred8 : Prop :=
  ∀ d J : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = d → ∀ (g : ℤ[X]) (x : F), g.Monic → g.discr ≠ 0 →
    aeval x g = 0 → IsDiscrNeZeroPred g J → ((J : ℝ) / 2 - 2) * ht x ≤
      Real.log |(g.discr : ℝ)| + Real.log |(NumberField.discr F : ℝ)| / d + C

def IsArtinGaloisEqPred1120 : Prop :=
  IsSeparableExistsPred14 → IsSeparableNatDegEqPred → DiscrLogAbsStruct2 → LogStruct28 → LogStruct16 →
    IsDiscrFinrankLogExistsPred8

def DiscrFinrankLogStruct24 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F) (B : ℝ), 1 ≤ B → IsIntegral ℤ x →
    IntermediateField.adjoin ℚ ({x} : Set F) = ⊤ →
    (∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) →
      Real.log |(NumberField.discr F : ℝ)| ≤
        finrank ℚ F * ((finrank ℚ F : ℝ) - 1) * Real.log (2 * B)

def IsDiscrLogNatDegEqZeroPred : Prop :=
  ∀ (g : ℤ[X]) (B : ℝ), g.Monic → 1 ≤ B →
    (∀ z : ℂ, aeval z g = 0 → ‖z‖ ≤ B) →
    Real.log |(g.discr : ℝ)| ≤ g.natDegree * ((g.natDegree : ℝ) - 1) * Real.log (2 * B)

def CoreArithmeticNs2708 : Prop :=
  ∀ r : ℕ, ∃ J : ℕ, ∃ B : ℝ, ∀ g : ℤ[X], g.Monic → g.natDegree ≤ r →
    g.discr ≠ 0 →
    IsDiscrNeZeroPred g J → ∀ z : ℂ, aeval z g = 0 → ‖z‖ ≤ B

def IsCoreArithmeticEqPred1640 : Prop :=
  IsDiscrFinrankLogExistsPred8 → FinrankLogNormStruct → ArtinGaloisStruct662 → DiscrFinrankLogStruct24 →
    IsDiscrLogNatDegEqZeroPred →
    CoreArithmeticNs2708

def IsNatDegNormAbsEqZeroPred : Prop :=
  ∀ (r : ℕ) (B : ℝ),
    {g : ℤ[X] | g.Monic ∧ g.natDegree ≤ r ∧
      ∀ z : ℂ, aeval z g = 0 → ‖z‖ ≤ B}.Finite

def IsDiscrEqPred2 : Prop := ∀ (g : ℤ[X]) (k : ℤ), (g.comp (X + C k)).discr = g.discr

def IsDiscrSeparableIffPred : Prop :=
  ∀ f : ℤ[X], f.Monic → ((f.map (Int.castRingHom ℚ)).Separable ↔ f.discr ≠ 0)

def IsArtinGaloisEqPred2002 : Prop :=
  CoreArithmeticNs2708 → IsNatDegNormAbsEqZeroPred → IsDiscrEqPred2 → IsDiscrSeparableIffPred → IsSeparableNatDegExistsPred4

def IsArtinGaloisEqPred934 : Prop := IsDiscrSeparableIffPred → IsSeparableNatDegExistsPred4 → IsTensorLiouvilleExistsPred24

def IsDiscrNatDegExistsPred : Prop :=
  ∀ f : ℤ[X], f.Monic → 1 ≤ f.natDegree →
    ∃ g : ℤ[X], g.Monic ∧ 1 ≤ g.natDegree ∧
    g.discr ≠ 0 ∧ g ∣ f ∧ f ∣ g ^ f.natDegree

def IsDiscrNatDegNeZeroPred4 : Prop :=
  ∀ (r : ℕ) (f g : ℤ[X]) (k y : ℤ), g.Monic → 2 ≤ g.natDegree → g.discr ≠ 0 →
    f.natDegree = r → g ∣ f → f ∣ g ^ r → f.eval k = y ^ r → f.eval k ≠ 0 →
      IsPrimeDvdPred24 g.discr (g.eval k)

def IsArtinGaloisEqPred184 : Prop :=
  CoreArithmeticNs2708 → IsNatDegNormAbsEqZeroPred → IsDiscrEqPred2 → IsDiscrNatDegExistsPred → IsDiscrNatDegNeZeroPred4 →
    IsNatDegExistsPred8

def IsNormExistsPred32 (S : Set ℂ) : Prop :=
  ∀ z ∈ S, ∀ w ∈ S, ∃ q : ℚ, ‖z - w‖ = (q : ℝ)

def IsMvpolyPolyExistsPred70 : Prop :=
  ∀ S : Set ℂ, IsNormExistsPred32 S → ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧
    ∀ z ∈ S, MvPolynomial.eval ![z.re, z.im] P = 0

def DyadicSignedPlaquetteExpansion : Prop :=
  ∀ S : Set ℂ, IsNormExistsPred32 S →
    (∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 1 ∧
      ∀ z ∈ S, MvPolynomial.eval ![z.re, z.im] P = 0) ∨
    ∃ (K : IntermediateField ℚ ℂ) (a b : ℂ), finrank ℚ K = 2 ∧ a ≠ 0 ∧
      (∀ x ∈ K, starRingEnd ℂ x ∈ K) ∧ (∃ x ∈ K, starRingEnd ℂ x ≠ x) ∧
      (∀ z ∈ S, a * z + b ∈ K) ∧
      ∀ z ∈ S, ∀ w ∈ S,
        ∃ q : ℚ, a * (z - w) * starRingEnd ℂ (a * (z - w)) = (q : ℂ) ^ 2

def MvpolyPolyFinrankStruct16 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F, τ ≠ AlgEquiv.refl → ∀ T : Set F,
    IsArtinGaloisExistsPred124 τ T → ∃ P : MvPolynomial (Fin 2) F, P ≠ 0 ∧
      ∀ x ∈ T, MvPolynomial.eval ![x, τ x] P = 0

def IsArtinGaloisEqPred1170 : Prop := DyadicSignedPlaquetteExpansion → MvpolyPolyFinrankStruct16 → IsMvpolyPolyExistsPred70

def IsArtinGaloisEqPred52 : Prop := IsMvpolyPolyExistsPred70 → IsMvpolyPolyEuclidExistsPred

def IsArtinGaloisEqPred2032 : Prop := IsMvpolyPolyEuclidExistsPred → IsEuclidEqPred2

def MvpolyPolyCardStruct38 : Prop :=
  ∀ (F : Type) [Field F] (s : Finset (F × F)), s.card ≤ 100 → ∃ P : MvPolynomial (Fin 2) F,
    P ≠ 0 ∧ P.totalDegree ≤ 13 ∧ ∀ p ∈ s, MvPolynomial.eval ![p.1, p.2] P = 0

def FinrankSeparableCardStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F, τ ≠ AlgEquiv.refl →
    ∀ (n : ℕ) (p : Fin n → F),
    (mvpolyPolyProdDef_50 p).Separable ∧ (mvpolyPolyProdDef_50 p).natDegree = (artinGaloisDef_966 τ p).card ∧
      ∀ z : F, aeval z (mvpolyPolyProdDef_50 p) = ∏ ρ ∈ artinGaloisDef_966 τ p, (z - ρ)

def PrimeSpectrumValStruct6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (τ : F ≃ₐ[ℚ] F) (v : HeightOneSpectrum (𝓞 F)) (w : F) (q : ℚ),
    w * τ w = (q : F) ^ 2 → v.valuation F w = WithZero.exp (-1) → v.valuation F (τ w) ≠ 1

def MvpolyPolyPrimeSpectrumStruct8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (P : MvPolynomial (Fin 2) F) (v : HeightOneSpectrum (𝓞 F)) (a b a' b' : F),
    (∀ m, v.valuation F (P.coeff m) ≤ 1) → v.valuation F a ≤ 1 → v.valuation F b ≤ 1 →
      v.valuation F a' ≤ 1 → v.valuation F b' ≤ 1 → v.valuation F (a - a') < 1 →
        v.valuation F (b - b') < 1 → MvPolynomial.eval ![a', b'] P = 0 →
          v.valuation F (MvPolynomial.eval ![a, b] P) < 1

open scoped Classical in
def AbelianHeightsRootsNs : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 →
    ∀ τ : F ≃ₐ[ℚ] F, τ ≠ AlgEquiv.refl →
    ∀ (T : Set F) (p : Fin 100 → F) (P : MvPolynomial (Fin 2) F), IsMvpolyPolyPropPred240 τ T p P →
      ∃ C : ℝ, ∀ z ∈ T, (∀ i, z ≠ p i ∧ z ≠ τ (p i)) → MvPolynomial.eval ![z, τ z] P ≠ 0 →
        IsPrimeSpectrumIdealNormIdealLtPred4 (mvpolyPolyProdDef_50 p) z ≤ IsPrimeSpectrumIdealNormIdealLtPred8 z + IsPrimeSpectrumIdealNormIdealLtPred8 (τ z) +
          abelianHeightsDef_184 (MvPolynomial.eval ![z, τ z] P) + ∑ i, ht (z - p i) / 2 +
            ∑ ρ ∈ artinGaloisDef_966 τ p \ Finset.univ.image p, ht (z - ρ) + C

def IsArtinGaloisEqPred924 : Prop :=
  ArtinGaloisStruct254 → AbelianHeightsStruct10 → PrimeSpectrumValStruct6 → MvpolyPolyPrimeSpectrumStruct8 →
    FinrankSeparableCardStruct → AbelianHeightsRootsNs

def MvpolyPolyFinrankStruct32 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 →
    ∀ τ : F ≃ₐ[ℚ] F, τ ≠ AlgEquiv.refl →
    ∀ (T : Set F) (p : Fin 100 → F) (P : MvPolynomial (Fin 2) F), IsMvpolyPolyPropPred240 τ T p P →
      P.totalDegree ≤ 13 → ∃ C : ℝ, ∀ z ∈ T, (∀ i, z ≠ p i ∧ z ≠ τ (p i)) →
        MvPolynomial.eval ![z, τ z] P ≠ 0 → ht z ≤ C

def IsArtinGaloisEqPred1654 : Prop :=
  FinrankStruct80 → AbelianHeightsRootsNs → FinrankSeparableCardStruct → ArtinGaloisStruct444 → AbelianHeightsStruct10 →
    MvpolyPolyTotDegStruct12 → ArtinGaloisStruct172 → LogStruct28 → ArtinGaloisStruct662 → MvpolyPolyFinrankStruct32

def IsArtinGaloisEqPred1742 : Prop := MvpolyPolyCardStruct38 → MvpolyPolyFinrankStruct32 → MvpolyPolyFinrankStruct16

end Corollaries
