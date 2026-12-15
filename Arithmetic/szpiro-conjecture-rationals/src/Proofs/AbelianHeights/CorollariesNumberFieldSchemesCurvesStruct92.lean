module
public import Proofs.AbelianHeights.CorollariesNumberFieldTwoCubic

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups Classical

section NumberField

variable {F : Type} [Field F] [NumberField F]

abbrev SchemesCurvesStruct92 (W : WeierstrassCurve F) : Type :=
  (W.baseChange (AlgebraicClosure F)).toAffine.Point

noncomputable def schemesCurvesDef_452 (W : WeierstrassCurve F) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    SchemesCurvesStruct92 W →+ SchemesCurvesStruct92 W :=
  Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)

def IsInjZmodEqZeroPred (W : WeierstrassCurve F) (p : ℕ) (e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W) : Prop :=
  Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range

def IsMatrixZmodExistsPred4 (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e, IsInjZmodEqZeroPred W p e ∧ ∀ g : SL(2, ZMod p), ∃ σ, ∀ v,
    schemesCurvesDef_452 W σ (e v) = e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

noncomputable def IsPrimeSpectrumIdealNormIdealLtPred2 (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x), log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

noncomputable def primeSpectrumIdealNormIdealDef_14 (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : condExp v W = 2), log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

end NumberField

def IsPrimeExistsPred88 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    3 ≤ p → ¬ IsMatrixZmodExistsPred4 W p → IsPrimeSpectrumIdealNormIdealLtPred2 (jInv W) ≤ 2 / (p + 1) * ht (jInv W) + C

def IsDiscrFinrankPrimeExistsPred : Prop :=
  ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 13 ≤ p → ¬ IsMatrixZmodExistsPred4 W p →
      ht (jInv W) ≤ 85 * primeSpectrumIdealNormIdealDef_14 W + A * (1 + log |(discr F : ℝ)|)

def PrimeSpectrumPrimeAbsStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))),
    {j : F | ∃ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 ∧ j = jInv W ∧ (∀ v ∉ S, condExp v W ≤ 1) ∧
      p.Prime ∧ 13 ≤ p ∧ ¬ IsMatrixZmodExistsPred4 W p}.Finite

def IsAbelianHeightsEqPred1136 : Prop := Uniform2 → IsDiscrFinrankPrimeExistsPred ∧ PrimeSpectrumPrimeAbsStruct

noncomputable def abelianHeightsDef_502 {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : K :=
  (∏ k ∈ Finset.Ico 1 p, twoCubic W ((k • T).xRep 0)) ^ 2 / W.Δ ^ (p - 1)

def AbelianHeightsStruct228 : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (C : VariableChange K),
    ∃ e : (C • W).toAffine.Point ≃+ W.toAffine.Point, ∀ P, P ≠ 0 →
      (e P).xRep 0 = (C.u : K) ^ 2 * P.xRep 0 + C.r

noncomputable def abelianHeightsDef_714 {K : Type} [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    (P : W.toAffine.Point) : ℝ := max (min (v (P.xRep 0)) 1) √(v W.b₈)

def IsAbelianHeightsNeZeroPred68 {K : Type} [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) : Prop :=
  v W.b₂ = 1 ∧ v W.b₄ ≤ v W.b₈ ∧ v W.b₆ ≤ v W.b₈ ∧ v W.b₈ < 1 ∧ W.b₈ ≠ 0

def AbelianHeightsStruct120 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    IsAbelianHeightsNeZeroPred68 v W → ∀ (P Q : W.toAffine.Point) (s t : ℝ), s = abelianHeightsDef_714 v W P →
      t = abelianHeightsDef_714 v W Q → ({abelianHeightsDef_714 v W (P + Q), abelianHeightsDef_714 v W (P - Q)} : Multiset ℝ) =
        {min s t / max s t, max (s * t) (v W.b₈ / (s * t))}

def PrimeStruct144 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    IsAbelianHeightsNeZeroPred68 v W → ∀ (p : ℕ) (T : W.toAffine.Point), p.Prime → 3 ≤ p → addOrderOf T = p →
      1 ≤ v (abelianHeightsDef_502 W p T) * v W.b₈ ^ (p - 1) ∨ v (abelianHeightsDef_502 W p T) ^ p = v W.b₈ ^ (p - 1)

def IsAbelianHeightsEqPred244 : Prop := AbelianHeightsStruct120 → PrimeStruct144

def PrimeStruct96 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    W.Δ ≠ 0 → v W.b₂ ≤ 1 → v W.b₄ ≤ 1 → v W.b₆ ≤ 1 → v W.b₈ ≤ 1 →
    ∀ (p : ℕ) (T : W.toAffine.Point), p.Prime → 3 ≤ p → addOrderOf T = p →
      v W.Δ ^ (p - 1) ≤ v (abelianHeightsDef_502 W p T)

def PrimeSpectrumPrimeStruct4 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p → abelianHeightsDef_502 W p T ≠ 0 ∧
      ∀ w : HeightOneSpectrum (𝓞 L),
        (0 ≤ valPrimeSpectrumDef_6 w (jInv W) → valPrimeSpectrumDef_6 w (abelianHeightsDef_502 W p T) ≤ 12 * (p - 1) * valPrimeSpectrumDef_6 w (6 : L)) ∧
        (valPrimeSpectrumDef_6 w (jInv W) < 0 → valPrimeSpectrumDef_6 w (abelianHeightsDef_502 W p T) ≤ (p - 1) * valPrimeSpectrumDef_6 w (jInv W) ∨
          p * valPrimeSpectrumDef_6 w (abelianHeightsDef_502 W p T) = -(p - 1) * valPrimeSpectrumDef_6 w (jInv W))

def IsAbelianHeightsEqPred792 : Prop := AbelianHeightsStruct228 → PrimeStruct144 → PrimeStruct96 → PrimeSpectrumPrimeStruct4

def IsSurjIffPred2 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), IsAbelianHeightsEqPred336 W L →
    ∃ φ : ℂ →+ W.toAffine.Point, Function.Surjective φ ∧ (∀ z, φ z = 0 ↔ z ∈ L.lattice) ∧
      ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12

def IsAbelianHeightsEqPred376 : Prop := IsAbelianHeightsExistsPred152 → IsSurjIffPred2

def IsDerivCardProdExistsPred : Prop :=
  ∀ (L L' : PeriodPair) (s : Finset ℂ), L.lattice ≤ L'.lattice → Even s.card →
    (∀ t ∈ s, t ∈ L'.lattice ∧ t ∉ L.lattice) → (∀ t ∈ s, ∀ t' ∈ s, t - t' ∈ L.lattice → t = t') →
    (∀ z ∈ L'.lattice, z ∈ L.lattice ∨ ∃ t ∈ s, z - t ∈ L.lattice) →
      (L'.g₂ ^ 3 - 27 * L'.g₃ ^ 2) * (∏ t ∈ s, L.derivWeierstrassP t) ^ 4 =
        (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) ^ (s.card + 1)

def IsAbelianHeightsEqPred128 : Prop := IsAbelianHeightsExistsPred152 → IsDerivCardProdExistsPred

def IsNormExistsPred24 : Prop :=
  ∃ C : ℝ, ∀ (L : PeriodPair) (ρ : ℝ), 0 < ρ → (∀ ω ∈ L.lattice, ω ≠ 0 → ρ ≤ ‖ω‖) →
    ‖L.g₂ ^ 3 - 27 * L.g₃ ^ 2‖ ≤ C / ρ ^ 12

def IsPrimeCardNormIffPred : Prop :=
  ∃ C : ℝ, ∀ (W : WeierstrassCurve ℂ) (p : ℕ), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    (∀ T : W.toAffine.Point, addOrderOf T = p →
      1 ≤ C * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖abelianHeightsDef_502 W p T‖) ∧
    ∃ s : Finset W.toAffine.Point, (∀ T, T ∈ s ↔ addOrderOf T = p) ∧ s.card = p ^ 2 - 1 ∧
      (p : ℂ) ^ (12 * (p - 1)) * ∏ T ∈ s, abelianHeightsDef_502 W p T = 1

def IsAbelianHeightsEqPred468 : Prop :=
  IsAbelianHeightsExistsPred252 → IsSurjIffPred2 → IsDerivCardProdExistsPred → IsNormExistsPred24 → IsNormNeZeroPred2 →
    IsPrimeCardNormIffPred

def PrimeProdZmodStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 →
    3 ≤ p → ∃ e, IsInjZmodEqZeroPred W p e ∧ (p : AlgebraicClosure F) ^ (12 * (p - 1)) *
      ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), abelianHeightsDef_502 _ p (e v) = 1

def IsAbelianHeightsEqPred550 : Prop := IsPrimeCardNormIffPred → PrimeProdZmodStruct

def IsMatrixPrimeCardExistsPred4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod p))), p ∣ Nat.card G →
    (∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ ∀ g ∈ G, ∃ c : ZMod p,
      (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = c • v) ∨
    ∀ g : SL(2, ZMod p), (g : GL (Fin 2) (ZMod p)) ∈ G

def IsPrimeExistsPred96 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : SchemesCurvesStruct92 W), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    (∀ σ, schemesCurvesDef_452 W σ T ∈ AddSubgroup.zmultiples T) →
      IsPrimeSpectrumIdealNormIdealLtPred2 (jInv W) ≤ 2 / (p + 1) * ht (jInv W) + C

def IsAbelianHeightsEqPred998 : Prop := PrimeSpectrumPrimeStruct4 → IsPrimeCardNormIffPred → IsPrimeExistsPred96

def IsGaloisFinrankPrimeExistsPred : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (L : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    FiniteDimensional F L → IsGalois F L → ¬ p ∣ finrank F L →
    (∀ σ ∈ L.fixingSubgroup, ∀ T : SchemesCurvesStruct92 W, p • T = 0 → schemesCurvesDef_452 W σ T = T) →
      IsPrimeSpectrumIdealNormIdealLtPred2 (jInv W) ≤ 1 / p * ht (jInv W) + C

def IsAbelianHeightsEqPred992 : Prop := PrimeSpectrumPrimeStruct4 → PrimeProdZmodStruct → IsGaloisFinrankPrimeExistsPred

def IsAbelianHeightsEqPred444 : Prop :=
  PrimeProdZmodStruct → IsMatrixPrimeCardExistsPred4 → IsPrimeExistsPred96 → IsGaloisFinrankPrimeExistsPred → IsPrimeExistsPred88

def AbelianHeightsStruct210 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 →
    logTameCond W ≤ IsPrimeSpectrumIdealNormIdealLtPred2 (jInv W) + 2 * primeSpectrumIdealNormIdealDef_14 W ∧ 0 ≤ primeSpectrumIdealNormIdealDef_14 W

def IsAbelianHeightsEqPred800 : Prop :=
  IsPrimeExistsPred88 → AbelianHeightsStruct210 → IsDiscrFinrankAbsExistsPred18 → IsDiscrFinrankPrimeExistsPred ∧ PrimeSpectrumPrimeAbsStruct

def IsPrimeCoprimeExistsPred6 : Prop :=
  ∃ N₁ : ℕ, ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → N₁ ≤ abelianHeightsDef_422 W →
    p.Prime → 13 ≤ p → IsMatrixZmodExistsPred4 (W.baseChange ℚ) p

def IsAbelianHeightsEqPred70 : Prop := IsPrimeExistsPred88 → IsAbsExistsPred280 → IsPrimeCoprimeExistsPred6

def IsAbelianHeightsEqPred194 : Prop := IsAbelianHeightsExistsPred226 → IsPrimeCoprimeExistsPred6

end Corollaries
