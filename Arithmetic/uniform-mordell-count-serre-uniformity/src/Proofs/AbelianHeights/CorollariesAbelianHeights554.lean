module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumFinrank
public import Proofs.AbelianHeights.CorollariesPrimeSpectrum64

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Module WeierstrassCurve
open scoped Classical

noncomputable def abelianHeightsDef_554 {L : Type} [Field L] (W : WeierstrassCurve L) (δ : L)
    (P : W.toAffine.Point) : L :=
  (36 * P.xRep 0 + 3 * W.b₂) / δ ^ 2

def ArtinGaloisNs222 {F : Type} [Field F] (K : IntermediateField F (AlgebraicClosure F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : Prop :=
  σ ∈ K.fixingSubgroup ∧ ∀ x, v x ≤ 1 → v (σ x - x) < 1

def PrimeProdStruct2 : Prop :=
  ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (W : WeierstrassCurve L) (δ : L) (p : ℕ)
    (T : W.toAffine.Point), IsNonarchimedean v → W.Δ ≠ 0 → p.Prime → 5 ≤ p → v (p : L) < 1 →
    v W.c₄ ^ 3 ≤ v W.Δ → δ ^ 12 = W.Δ → addOrderOf T = p →
      v (abelianHeightsDef_502 W p T) =
        ∏ k ∈ Finset.Ico 1 p, max 1 (v (abelianHeightsDef_554 W δ (k • T))) ^ 6

def PrimeSpectrumPrimeValStruct8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (K : IntermediateField F (AlgebraicClosure F)) (w : HeightOneSpectrum (𝓞 F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W), W.Δ ≠ 0 → 5 ≤ p → FiniteDimensional F K →
    w.valuation F (p : F) < 1 → IsPrimeSpectrumPropPred8 w v D → IsInjZmodEqZeroPred W p e →
    (p : AlgebraicClosure F) ^ (12 * (p - 1)) *
      ∏ a ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), abelianHeightsDef_502 _ p (e a) = 1 →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : SchemesCurvesStruct92 W, p • T = 0 →
      schemesCurvesDef_452 W σ T ∈ AddSubgroup.zmultiples T) →
    (∀ T : SchemesCurvesStruct92 W, addOrderOf T = p →
      1 ≤ v (abelianHeightsDef_502 (W.baseChange (AlgebraicClosure F)) p T)) →
    12 * finrank F K * finrank ℚ F < p →
      ∃ T : SchemesCurvesStruct92 W, addOrderOf T = p ∧
        v (abelianHeightsDef_502 (W.baseChange (AlgebraicClosure F)) p T) ≤ 1

def PrimeStruct4 : Prop :=
  ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (W : WeierstrassCurve L) (δ : L) (p : ℕ)
    (T : W.toAffine.Point), IsNonarchimedean v → W.Δ ≠ 0 → p.Prime → 5 ≤ p → v (p : L) < 1 →
    v W.c₄ ^ 3 ≤ v W.Δ → δ ^ 12 = W.Δ → addOrderOf T = p →
    (∀ k ∈ Finset.Ico 1 p, v (abelianHeightsDef_554 W δ (k • T)) ≤ 1) →
    ∀ a b : ℤ, a • T ≠ 0 → b • T ≠ 0 →
      v (abelianHeightsDef_554 W δ (a • T) - abelianHeightsDef_554 W δ (b • T)) < 1 →
        a • T = b • T ∨ a • T = -(b • T)

def PrimeStruct146 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F)
    (v : AbsoluteValue (AlgebraicClosure F) ℝ) (δ : AlgebraicClosure F) (p : ℕ)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : SchemesCurvesStruct92 W) (c : ℤ),
    IsNonarchimedean v → W.Δ ≠ 0 → p.Prime → 5 ≤ p → v (p : AlgebraicClosure F) < 1 →
    δ ^ 12 = (W.baseChange (AlgebraicClosure F)).Δ → (∀ x, v x ≤ 1 → v (σ x - x) < 1) →
    schemesCurvesDef_452 W σ P = c • P → v (abelianHeightsDef_554 (W.baseChange (AlgebraicClosure F)) δ P) ≤ 1 →
      v (abelianHeightsDef_554 (W.baseChange (AlgebraicClosure F)) δ ((c ^ 6) • P) -
        abelianHeightsDef_554 (W.baseChange (AlgebraicClosure F)) δ P) < 1

def PrimeSpectrumPrimeValStruct28 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (K : IntermediateField F (AlgebraicClosure F)) (w : HeightOneSpectrum (𝓞 F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (T : SchemesCurvesStruct92 W),
    W.Δ ≠ 0 → p.Prime → 20 ≤ p → FiniteDimensional F K → w.valuation F (p : F) < 1 →
    IsPrimeSpectrumPropPred8 w v D →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : SchemesCurvesStruct92 W, p • T = 0 →
      schemesCurvesDef_452 W σ T ∈ AddSubgroup.zmultiples T) → addOrderOf T = p →
    (∀ σ, ArtinGaloisNs222 K v σ → ∃ c : ℤ, schemesCurvesDef_452 W σ T = c • T ∧ (c : ZMod p) ^ 12 = 1) →
      p - 1 ≤ 6 * finrank F K * finrank ℚ F

def IsAbelianHeightsEqPred76 : Prop :=
  PrimeProdStruct2 → PrimeSpectrumPrimeValStruct8 → PrimeStruct4 → PrimeStruct146 →
    PrimeSpectrumPrimeValStruct28 → PrimeSpectrumStruct16 → PrimeProdZmodStruct → PrimeSpectrumFinrankPrimeStruct4

def PrimeSpectrumFinrankPrimeStruct14 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (K : IntermediateField F (AlgebraicClosure F))
    (w : HeightOneSpectrum (𝓞 F)) (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (p : ℕ) (ζ : AlgebraicClosure F),
    p.Prime → FiniteDimensional F K → w.valuation F (p : F) < 1 → IsPrimeSpectrumPropPred8 w v D →
    IsPrimitiveRoot ζ p →
      p - 1 ≤ finrank F K * finrank ℚ F * {y | ∃ σ, ArtinGaloisNs222 K v σ ∧ σ ζ = y}.ncard

def IsAbelianHeightsEqPred80 : Prop :=
  MatrixPrimeZmodStruct16 → CoreArithmeticNs1998 → MatrixLinearNs2628 → IsNormExistsPred78 → PrimeSpectrumFinrankPrimeStruct14 →
    PrimeSpectrumPrimeValStruct28

def PrimeSpectrumStruct20 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (K : IntermediateField F (AlgebraicClosure F))
    (w : HeightOneSpectrum (𝓞 F)) (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)), FiniteDimensional F K →
    IsPrimeSpectrumPropPred8 w v D → ∀ x : AlgebraicClosure F,
      ∃ (s : Finset (AlgebraicClosure F)) (c : F) (e : ℕ),
        (∀ y, y ∈ s ↔ ∃ σ, ArtinGaloisNs222 K v σ ∧ σ x = y) ∧ 1 ≤ e ∧ e ≤ finrank F K ∧
          v (∏ y ∈ s, y) ^ e = v (algebraMap F _ c)

def IsAbelianHeightsEqPred996 : Prop := PrimeSpectrumStruct20 → PrimeSpectrumFinrankPrimeStruct14

end Corollaries
