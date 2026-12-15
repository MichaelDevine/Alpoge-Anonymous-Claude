module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticNs1998

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix PowerSeries WeierstrassCurve
open scoped MatrixGroups ModularForm Classical

def abelianHeightsDef_732 : ℕ := 2 ^ 2 ^ 2170

def FinrankPrimeStruct16 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    abelianHeightsDef_732 ≤ p → 120 * finrank ℚ F + 1 < p → ¬ IsMatrixZmodExistsPred4 W p →
      ht (jInv W) ≤ log p ^ 21 ∨ logarithmicRadical (jInv W / 1728) ≤ 47 / 48 * ht (jInv W) + log p ^ 4

def FinrankPrimeStruct2 (c γ : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → IsAbelianHeightsExistsPred52 W →
    p.Prime → ¬ IsMatrixZmodExistsPred4 W p → (p : ℝ) ≤ c * (finrank ℚ F + ht (jInv W)) ^ γ

def IsDiscrFinrankPrimeNeZeroPred6 : Prop :=
  ∀ (c γ d : ℕ) (A : ℝ), FinrankPrimeStruct2 c γ → ArtinGaloisNs1958 d (1 / 100) A →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (W : WeierstrassCurve F) (p : ℕ),
      W.Δ ≠ 0 → IsAbelianHeightsExistsPred52 W → p.Prime → ¬ IsMatrixZmodExistsPred4 W p →
        (p : ℝ) ≤ abelianHeightsDef_732 + 120 * d + 1 + (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
          c * (2 * (d + 100 * |A| * (1 + log |(discr F : ℝ)|))) ^ γ

def IsAbelianHeightsEqPred772 : Prop := FinrankPrimeStruct16 → IsDiscrFinrankPrimeNeZeroPred6

def IsMatrixDetPrimeExistsPred4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod p))), 5 ≤ p → ¬ p ∣ Nat.card G →
    (∃ J : Matrix (Fin 2) (Fin 2) (ZMod p), J.trace = 0 ∧ J.det ≠ 0 ∧
      ∀ g ∈ G, g.1 * J = J * g.1 ∨ g.1 * J = -(J * g.1)) ∨
    (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ) ∧
      ∀ g ∈ G, ∃ e ∈ Finset.Icc 1 5, g ^ e ∈ Subgroup.center (GL (Fin 2) (ZMod p))

noncomputable def abelianHeightsDef_226 {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : K :=
  (W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p,
    (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄)) ^ 3 * abelianHeightsDef_502 W p T / W.Δ

def PrimeStruct140 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p → ht (abelianHeightsDef_226 W p T) ≤ ht (jInv W) + 100 * log p

def IsMvpolyPolyCoeffEqZeroPred2 {K : Type} [Field K] (j₀ u : K) (φ : K⟦X⟧) : Prop :=
  constantCoeff φ = 0 ∧ coeff 1 φ = u ∧ ∀ x y : K⟦X⟧, x = C j₀ + X → y = C j₀ + φ →
    (2 * derivative φ * derivative (derivative (derivative φ)) - 3 * derivative (derivative φ) ^ 2) *
        (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
      derivative φ ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) =
      derivative φ ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2)

def IsPolyCoeffNatDegIffPred : Prop :=
  ∀ j₀ : ℤ, j₀ = 0 ∨ j₀ = 1728 → ∃ P : ℕ → Polynomial ℤ, (∀ n, (P n).natDegree ≤ n ∧
    ∀ i, ((P n).coeff i).natAbs ≤ (6 * (3 * n + 1).factorial) ^ (200 * n)) ∧
    ∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), u ≠ 0 → (IsMvpolyPolyCoeffEqZeroPred2 (j₀ : K) u φ ↔
      ∀ n, ((6 * (3 * n + 1).factorial : ℕ) : K) ^ (100 * n) * coeff n φ = Polynomial.aeval u (P n))

def IsAbelianHeightsExistsPred16 {K : Type} [Field K] (p : ℕ) (j₀ : ℤ) (u : K) : Prop :=
  ∃ (a b : ℤ) (θ : K), (j₀ = 1728 ∧ θ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p ∧ u * p ^ 2 = (a + b * θ) ^ 4) ∨
    (j₀ = 0 ∧ θ ^ 2 + θ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p ∧ u * p ^ 3 = (a + b * θ) ^ 6)

def IsMvpolyPolyPrimeNeZeroPred14 : Prop :=
  ∀ (p : ℕ) (j₀ : ℤ) (u : ℂ) (φ : ℂ⟦X⟧) (A : MvPolynomial (Fin 2) ℂ), p.Prime → 5 ≤ p →
    IsAbelianHeightsExistsPred16 p j₀ u → IsMvpolyPolyCoeffEqZeroPred2 (j₀ : ℂ) u φ → A ≠ 0 → A.degreeOf 1 ≤ p →
      MvPolynomial.aeval ![C (j₀ : ℂ) + X, C (j₀ : ℂ) + φ] A ≠ 0

def MvpolyPolyIrredStruct : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (u : K) (φ : K⟦X⟧) (A : MvPolynomial (Fin 2) K) (δ : ℕ),
    j₀ = 0 ∨ j₀ = 1728 → u ≠ 0 → IsMvpolyPolyCoeffEqZeroPred2 (j₀ : K) u φ → Irreducible A → (∀ i, A.degreeOf i ≤ δ) →
    (X : K⟦X⟧) ^ (60 * δ ^ 2 + 1) ∣ MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] A →
      MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] A = 0

def IsValPrimeSpectrumLtPred {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
    (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[F] L) : Prop :=
  ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1

def IsPrimeSpectrumPropPred22 {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L] (W : WeierstrassCurve F)
    (p : ℕ) (T : (W.baseChange L).toAffine.Point) (w : HeightOneSpectrum (𝓞 L)) : Prop :=
  w.valuation L (6 * p : L) = 1 ∧ w.valuation L (algebraMap F L (W.c₄ ^ 3 / W.Δ)) ≤ 1 ∧
    ∃ σ : L ≃ₐ[F] L, IsValPrimeSpectrumLtPred w σ ∧
      Affine.Point.map (W' := W) (σ : L →ₐ[F] L) T ∈ AddSubgroup.zmultiples T ∧
      ∃ S : (W.baseChange L).toAffine.Point, p • S = 0 ∧
        (Affine.Point.map (W' := W) (σ : L →ₐ[F] L) S).xRep ≠ S.xRep

def PrimeSpectrumPrimeValStruct4 : Prop :=
  ∀ (F L : Type) [Field F] [Field L] [NumberField L] [Algebra F L] (W : WeierstrassCurve F) (p : ℕ)
    (T : (W.baseChange L).toAffine.Point) (w : HeightOneSpectrum (𝓞 L)) (ξ : L), W.Δ ≠ 0 → p.Prime →
    5 ≤ p → addOrderOf T = p → IsPrimitiveRoot ξ 12 → IsPrimeSpectrumPropPred22 W p T w →
      ∃ (j₀ : ℤ) (u : L) (φ : L⟦X⟧), IsAbelianHeightsExistsPred16 p j₀ u ∧ IsMvpolyPolyCoeffEqZeroPred2 (j₀ : L) u φ ∧
        w.valuation L (jInv (W.baseChange L) - j₀) < 1 ∧ ∀ μ : ℕ,
          w.valuation L (coeff μ φ) ≤ 1 ∧ w.valuation L (abelianHeightsDef_226 (W.baseChange L) p T - j₀ -
            (trunc μ φ).eval (jInv (W.baseChange L) - j₀)) ≤
              w.valuation L (jInv (W.baseChange L) - j₀) ^ μ

def IsDetNormSumEventuallyPred : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (W : WeierstrassCurve F) (p : ℕ) (T : (W.baseChange L).toAffine.Point)
    (S : Finset (HeightOneSpectrum (𝓞 L))), W.Δ ≠ 0 → p.Prime → abelianHeightsDef_344 ≤ p →
    addOrderOf T = p → (∀ w ∈ S, IsPrimeSpectrumPropPred22 W p T w) → ht (jInv W) ≤ log p ^ 3 ∨
      (∑ w ∈ S, (valPrimeSpectrumDef_6 w (algebraMap F L (jInv W * (jInv W - 1728))) : ℝ) *
        log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ ht (jInv W) / 5000 + log p ^ 3

def IsLinearRecurrenceEqPred56 : Prop :=
  PrimeStruct140 → IsPolyCoeffNatDegIffPred → IsMvpolyPolyPrimeNeZeroPred14 → MvpolyPolyIrredStruct → PrimeSpectrumPrimeValStruct4 → IsDetNormSumEventuallyPred

def PrimeSpectrumGaloisIdealStruct6 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    (W : WeierstrassCurve F) (p e : ℕ) (S : (W.baseChange L).toAffine.Point)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)), W.Δ ≠ 0 → p.Prime → 5 ≤ p →
    e = 2 ∨ e = 3 → addOrderOf S = p → w.asIdeal.LiesOver v.asIdeal → v.valuation F (6 * p : F) = 1 →
    0 ≤ valPrimeSpectrumDef_6 v (jInv W) → ¬ (e : ℤ) ∣ valPrimeSpectrumDef_6 v W.Δ → ∃ σ : L ≃ₐ[F] L, IsValPrimeSpectrumLtPred w σ ∧
      (Affine.Point.map (W' := W) (σ : L →ₐ[F] L) S).xRep ≠ S.xRep ∧
      ∀ R : (W.baseChange L).toAffine.Point, p • R = 0 →
        (Affine.Point.map (W' := W) ((σ ^ e : L ≃ₐ[F] L) : L →ₐ[F] L) R).xRep = R.xRep

noncomputable def abelianHeightsDef_304 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (p e : ℕ) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (6 * p : F) = 1 ∧ 0 ≤ valPrimeSpectrumDef_6 v (jInv W) ∧
    ¬ (e : ℤ) ∣ valPrimeSpectrumDef_6 v W.Δ), log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def WittSubspaceNs102 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → W.c₄ ≠ 0 →
    W.c₆ ≠ 0 → p.Prime → 5 ≤ p →
      logarithmicRadical (jInv W / 1728) ≤ 5 / 6 * ht (jInv W) + IsPrimeSpectrumIdealNormIdealLtPred2 (jInv W) + abelianHeightsDef_304 W p 2 +
        abelianHeightsDef_304 W p 3 + 20 * log p ∧
      (PrimeSpectrumNormStruct W p 2 → logarithmicRadical (jInv W / 1728) ≤
        23 / 24 * ht (jInv W) + IsPrimeSpectrumIdealNormIdealLtPred2 (jInv W) + 40 * log p) ∧
      (PrimeSpectrumNormStruct W p 10 → logarithmicRadical (jInv W / 1728) ≤
        23 / 24 * ht (jInv W) + IsPrimeSpectrumIdealNormIdealLtPred2 (jInv W) + abelianHeightsDef_304 W p 3 + 40 * log p)

def FinrankPrimeStruct8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : Fin 2 → SchemesCurvesStruct92 W),
    W.Δ ≠ 0 → p.Prime → abelianHeightsDef_344 ≤ p → 2 * finrank ℚ F + 1 < p → (∀ i, addOrderOf (T i) = p) →
    T 1 ∉ AddSubgroup.zmultiples (T 0) →
    (∀ σ i, ∃ j, schemesCurvesDef_452 W σ (T i) ∈ AddSubgroup.zmultiples (T j)) →
      ht (jInv W) ≤ log p ^ 21 ∨ PrimeSpectrumNormStruct W p (if p % 3 = 2 then 2 else 10)

def FinrankPrimeZmodStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W) (G : Subgroup (GL (Fin 2) (ZMod p))), W.Δ ≠ 0 →
    abelianHeightsDef_732 ≤ p → 120 * finrank ℚ F + 1 < p → IsInjZmodEqZeroPred W p e →
    (∀ σ, ∃ g ∈ G, ∀ v, schemesCurvesDef_452 W σ (e v) = e (g.1 *ᵥ v)) →
    (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ) →
    (∀ g ∈ G, ∃ n ∈ Finset.Icc 1 5, g ^ n ∈ Subgroup.center (GL (Fin 2) (ZMod p))) →
      ht (jInv W) ≤ log p ^ 21 ∨ PrimeSpectrumNormStruct W p (if p % 3 = 2 then 2 else 10)

def IsPrimeNeZeroPred12 : Prop :=
  PrimeProdZmodStruct → IsMatrixPrimeCardExistsPred4 → IsMatrixDetPrimeExistsPred4 → IsDetNormSumEventuallyPred → PrimeSpectrumGaloisIdealStruct6 → WittSubspaceNs102 →
    FinrankPrimeStruct8 → FinrankPrimeZmodStruct → FinrankPrimeStruct10 →
    (∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
      3 ≤ p → ¬ IsMatrixZmodExistsPred4 W p → IsPrimeSpectrumIdealNormIdealLtPred2 (jInv W) ≤ 2 / (p + 1) * ht (jInv W) + 80) →
      FinrankPrimeStruct16

end Corollaries
