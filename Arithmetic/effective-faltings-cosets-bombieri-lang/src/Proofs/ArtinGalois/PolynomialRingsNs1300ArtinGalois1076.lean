module
public import Proofs.ArtinGalois.CorollariesDefsPrimeSpectrumIdeal

@[expose] public section

noncomputable section

namespace Corollaries.PolynomialRingsNs1300

open NumberField IsDedekindDomain Module Polynomial AbcStatement IntermediateField

open scoped Classical in
def artinGaloisDef_1076 (z : ℂ) : ℝ :=
  if h : IsAlgebraic ℚ z then
    haveI : FiniteDimensional ℚ ℚ⟮z⟯ := IntermediateField.adjoin.finiteDimensional h.isIntegral
    haveI : NumberField ℚ⟮z⟯ := ⟨⟩
    ht (IntermediateField.AdjoinSimple.gen ℚ z)
  else 0

def IsSeparableNatDegExistsPred2 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ M : ℕ, ∀ f : ℚ[X], f.Separable → f.natDegree = r →
    ¬ ∀ i : ℕ, i < M → IsSquare (f.eval (i : ℚ))

def IsSeparableNatDegExistsPred8 : Prop :=
  ∃ M : ℕ, ∀ g : ℚ[X], g.Separable → g.natDegree = 3 → ∀ a b : ℚ, b ≠ 0 →
    ¬ ∀ i : ℕ, i < M → IsSquare (g.eval (a + b * i))

def IsArtinGaloisEqPred328 : Prop := IsSeparableExistsPred14 → IsSeparableNatDegExistsPred2

def IsArtinGaloisEqPred2140 : Prop := IsSeparableExistsPred14 → IsSeparableNatDegExistsPred8

def IsArtinGaloisEqPred62 : Prop := IsSeparableNatDegExistsPred2 → IsSeparableNatDegExistsPred8

def WittSubspaceNs84 : Prop :=
  ∀ f : ℚ[X], f ≠ 0 → ∃ (c : ℤ) (s : ℚ) (g : ℤ[X]), Squarefree c ∧ s ≠ 0 ∧ g.IsPrimitive ∧
    f = Polynomial.C ((c : ℚ) * s ^ 2) * g.map (Int.castRingHom ℚ)

def IsNatDegLePred18 : Prop :=
  ∀ (r J : ℕ) (c : ℤ) (g : ℤ[X]), Squarefree c → g.IsPrimitive → g.natDegree ≤ r → r < J →
    (∀ i : ℕ, i < J → IsSquare (c * g.eval (i : ℤ))) → c ∣ (r.factorial : ℤ)

def IsArtinGaloisNeZeroPred28 : Prop :=
  ∀ c m : ℤ, m ≠ 0 → IsSquare (c * m) → IsPrimeDvdPred24 c m

def IsDiscrSeparableNatDegNeZeroPred : Prop :=
  ∀ g : ℤ[X], 1 ≤ g.natDegree → (g.map (Int.castRingHom ℚ)).Separable → g.discr ≠ 0

def IsDiscrLogNatDegLePred : Prop :=
  ∀ g : ℤ[X], 1 ≤ g.natDegree →
    Real.log |(g.discr : ℝ)| ≤ g.natDegree * ((g.natDegree : ℝ) - 1) * Real.log 2 +
      (2 * (g.natDegree : ℝ) - 2) * Real.log (g.map (Int.castRingHom ℂ)).mahlerMeasure

def IsLogNatDegNeZeroPred : Prop :=
  ∀ g : ℤ[X], g.IsPrimitive → g ≠ 0 →
    Real.log (g.map (Int.castRingHom ℂ)).mahlerMeasure ≤ ((g.natDegree : ℝ) + 1) *
      ((g.map (Int.castRingHom ℂ)).roots.map
        fun z => ((minpoly ℚ z).natDegree : ℝ) * artinGaloisDef_1076 z).sum

def PrimeSpectrumDiscrValStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : ℤ[X]) (x : F) (i D : ℤ)
      (v : HeightOneSpectrum (𝓞 F)), aeval x g = 0 → g.leadingCoeff * g.discr ∣ D →
    g.eval i ≠ 0 → IsPrimeDvdPred24 D (g.eval i) → v.valuation F (x - (i : F)) < 1 →
      v.valuation F (D : F) = 1 → v.valuation F (x - (i : F)) ≤ WithZero.exp (-2)

def DiscrLogAbsStruct4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : ℤ[X]) (x : F) (J : ℕ) (D : ℤ), D ≠ 0 →
    g.leadingCoeff * g.discr ∣ D → aeval x g = 0 →
    (∀ i : ℕ, i < J → g.eval (i : ℤ) ≠ 0 ∧ IsPrimeDvdPred24 D (g.eval (i : ℤ))) →
      IsPrimeSpectrumIdealNormIdealLtPred4 (prodDef_96 J) x ≤
        Real.log |(D : ℝ)| + ∑ i ∈ Finset.range J, ht (x - (i : F)) / 2

def IsArtinGaloisEqPred984 : Prop :=
  ArtinGaloisStruct254 → LogAbsStruct → PrimeSpectrumDiscrValStruct2 → DiscrLogAbsStruct4

def IsDiscrFinrankLogExistsPred24 : Prop :=
  ∀ d J : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (g : ℤ[X]) (x : F) (D : ℤ), D ≠ 0 → g.leadingCoeff * g.discr ∣ D → aeval x g = 0 →
    (∀ i : ℕ, i < J → g.eval (i : ℤ) ≠ 0 ∧ IsPrimeDvdPred24 D (g.eval (i : ℤ))) →
      ((J : ℝ) / 2 - 2) * ht x ≤
        Real.log |(D : ℝ)| + Real.log |(NumberField.discr F : ℝ)| / d + C

def IsArtinGaloisEqPred1240 : Prop :=
  IsSeparableExistsPred14 → IsSeparableNatDegEqPred → DiscrLogAbsStruct4 → LogStruct28 → LogStruct16 →
    IsDiscrFinrankLogExistsPred24

def IsCoprimeAbsLePred : Prop :=
  ∀ r : ℕ, ∃ J : ℕ, r < J ∧ ∃ B : ℝ, ∀ (g : ℤ[X]) (c : ℤ), g.IsPrimitive → g.natDegree ≤ r →
    g.discr ≠ 0 → c ≠ 0 → c ∣ (r.factorial : ℤ) →
    (∀ i : ℕ, i < J → g.eval (i : ℤ) ≠ 0 ∧ IsPrimeDvdPred24 c (g.eval (i : ℤ))) →
      (g.map (Int.castRingHom ℂ)).mahlerMeasure ≤ B

def IsPolynomialRingsLePred148 : Prop :=
  IsDiscrFinrankLogExistsPred24 → IsLogNatDegNeZeroPred → IsDiscrLogNatDegLePred → DiscrFinrankLogStruct24 → ArtinGaloisStruct662 →
    IsCoprimeAbsLePred

def IsArtinGaloisEqPred1420 : Prop :=
  IsCoprimeAbsLePred → WittSubspaceNs84 → IsNatDegLePred18 → IsArtinGaloisNeZeroPred28 →
    IsDiscrSeparableNatDegNeZeroPred → IsSeparableNatDegExistsPred2

end Corollaries.PolynomialRingsNs1300
