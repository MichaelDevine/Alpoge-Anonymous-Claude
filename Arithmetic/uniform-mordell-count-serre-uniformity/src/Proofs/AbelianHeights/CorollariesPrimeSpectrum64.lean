module
public import Proofs.AbelianHeights.CorollariesMatrixCardZmod
public import Proofs.AbelianHeights.CorollariesDetPrimeZmod

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups Classical

def primeSpectrumDef_64 {K : Type} [Field K] (j : K) : WeierstrassCurve K :=
  ⟨1, 0, 0, -36 / (j - 1728), -1 / (j - 1728)⟩

def IsPrimeSpectrumPropPred8 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) : Prop :=
  IsNonarchimedean v ∧ (1 : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) ∈ D ∧
    (∀ x : F, x ≠ 0 → v (algebraMap F _ x) = (Ideal.absNorm w.asIdeal : ℝ) ^ (-valPrimeSpectrumDef_6 w x)) ∧
    (∀ σ ∈ D, ∀ x, v (σ x) = v x) ∧
    ∀ x : AlgebraicClosure F, ∃ (s : Finset (AlgebraicClosure F)) (c : F),
      (∀ y, y ∈ s ↔ ∃ σ ∈ D, σ x = y) ∧ v (∏ y ∈ s, y) = v (algebraMap F _ c)

def PrimeSpectrumStruct16 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)),
    ∃ v D, IsPrimeSpectrumPropPred8 w v D

def PrimeSpectrumFinrankPrimeStruct8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (p : ℕ)
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (ζ : AlgebraicClosure F),
    p.Prime → IsPrimeSpectrumPropPred8 w v D → w.valuation F (p : F) < 1 → IsPrimitiveRoot ζ p →
      p - 1 ≤ finrank ℚ F * {y | ∃ σ ∈ D, σ ζ = y}.ncard

def AbelianHeightsStruct32 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 → jInv W ≠ 0 →
    jInv W ≠ 1728 → (primeSpectrumDef_64 (jInv W)).Δ ≠ 0 ∧ jInv (primeSpectrumDef_64 (jInv W)) = jInv W ∧
      ∃ φ : SchemesCurvesStruct92 W ≃+ SchemesCurvesStruct92 (primeSpectrumDef_64 (jInv W)),
        (∀ σ, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
          ∀ P, φ (schemesCurvesDef_452 W σ P) = s • schemesCurvesDef_452 (primeSpectrumDef_64 (jInv W)) σ (φ P)) ∧
        ∀ (p : ℕ) (T : SchemesCurvesStruct92 W), addOrderOf T = p →
          abelianHeightsDef_502 (W.baseChange (AlgebraicClosure F)) p T =
          abelianHeightsDef_502 ((primeSpectrumDef_64 (jInv W)).baseChange (AlgebraicClosure F)) p (φ T)

def PrimeInjZmodStruct : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ W.toAffine.Point), IsNonarchimedean v → IsAbelianHeightsNeZeroPred68 v W → 3 ≤ p →
    Function.Injective e → (∀ a, abelianHeightsDef_714 v W (e a) = 1) ∨
      ∃ u : Fin 2 → ZMod p, u ≠ 0 ∧ (∀ c : ZMod p, abelianHeightsDef_714 v W (e (c • u)) = 1) ∧
        ∀ a b, abelianHeightsDef_714 v W (e a) = abelianHeightsDef_714 v W (e b) →
        (∃ c : ZMod p, a - b = c • u) ∨ ∃ c : ZMod p, a + b = c • u

def IsAbelianHeightsEqPred96 : Prop := AbelianHeightsStruct120 → PrimeInjZmodStruct

def PrimeStruct92 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point), IsNonarchimedean v → IsAbelianHeightsNeZeroPred68 v W → p.Prime → 5 ≤ p →
    v (p : K) < 1 → addOrderOf T = p → (∀ k : ℕ, abelianHeightsDef_714 v W (k • T) = 1) →
      1 ≤ v (abelianHeightsDef_502 W p T) * v W.b₈ ^ (p - 1)

def PrimeSpectrumPrimeValStruct10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (w : HeightOneSpectrum (𝓞 F)) (e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W), W.Δ ≠ 0 →
    5 ≤ p → w.valuation F (p : F) < 1 → IsInjZmodEqZeroPred W p e →
    12 * valPrimeSpectrumDef_6 w (p : F) < -((p : ℤ) ^ 2 - 1) * valPrimeSpectrumDef_6 w (jInv W) →
      ∃ (v : AbsoluteValue (AlgebraicClosure F) ℝ)
        (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (u : Fin 2 → ZMod p),
        IsPrimeSpectrumPropPred8 w v D ∧ u ≠ 0 ∧
        v (algebraMap F _ (jInv W)) ^ (p - 1) ≤
          v (abelianHeightsDef_502 (W.baseChange (AlgebraicClosure F)) p (e u)) ∧
        (∀ σ ∈ D, ∃ s : ZMod p, (s = 1 ∨ s = -1) ∧
          ∀ a, ∃ c : ZMod p, schemesCurvesDef_452 W σ (e a) = e (s • a + c • u)) ∧
        ∀ ζ : AlgebraicClosure F, IsPrimitiveRoot ζ p →
          p - 1 ≤ finrank ℚ F * {y | ∃ σ ∈ D, σ ζ = y}.ncard

def IsAbelianHeightsEqPred962 : Prop :=
  PrimeSpectrumStruct16 → PrimeSpectrumFinrankPrimeStruct8 → AbelianHeightsStruct32 → PrimeInjZmodStruct → PrimeStruct92 →
    PrimeProdZmodStruct → PrimeSpectrumPrimeValStruct10

def PrimeSpectrumFinrankPrimeStruct12 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (w : HeightOneSpectrum (𝓞 F)) (e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W), W.Δ ≠ 0 →
    20 ≤ p → w.valuation F (p : F) < 1 → IsInjZmodEqZeroPred W p e →
    12 * valPrimeSpectrumDef_6 w (p : F) < -((p : ℤ) ^ 2 - 1) * valPrimeSpectrumDef_6 w (jInv W) →
    ∀ S : Finset (ZMod p), finrank ℚ F * S.card < p - 1 →
      ∃ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (u : Fin 2 → ZMod p) (t s : ZMod p),
        u ≠ 0 ∧ t ∉ S ∧ (s = 1 ∨ s = -1) ∧ schemesCurvesDef_452 W σ (e u) = e ((t * s) • u) ∧
        (∀ a, ∃ c : ZMod p, schemesCurvesDef_452 W σ (e a) = e (s • a + c • u)) ∧
        ∀ x y : F, w.valuation F x < 1 → w.valuation F y < 1 →
          abelianHeightsDef_502 (W.baseChange (AlgebraicClosure F)) p (e u) ^ 2 -
            algebraMap F _ x * abelianHeightsDef_502 (W.baseChange (AlgebraicClosure F)) p (e u) +
              algebraMap F _ y ≠ 0

def IsAbelianHeightsEqPred1070 : Prop :=
  PrimeSpectrumPrimeValStruct10 → MatrixPrimeZmodStruct16 → CoreArithmeticNs1998 → MatrixLinearNs2628 → IsNormExistsPred78 →
    PrimeSpectrumFinrankPrimeStruct12

def IsAbelianHeightsEqPred1028 : Prop := PrimeSpectrumFinrankPrimeStruct12 → PrimeSpectrumFinrankPrimeStruct2

def IsAbelianHeightsEqPred434 : Prop := PrimeSpectrumFinrankPrimeStruct12 → PrimeProdZmodStruct → PrimeSpectrumFinrankPrimeStruct10

end Corollaries
