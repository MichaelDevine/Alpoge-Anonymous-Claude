module

public import Proofs.AbelianHeights.CorollariesNumberFieldSchemesCurvesStruct92

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups Classical

def abelianHeightsDef_466 {K : Type} [Field K] (W : WeierstrassCurve K) (x y : K) : K :=
  (x * y) ^ 2 - W.b₄ * (x * y) - W.b₆ * (x + y) - W.b₈

def abelianHeightsDef_458 {K : Type} [Field K] (W : WeierstrassCurve K) (x y : K) : K :=
  2 * (x + y) * (x * y) + W.b₂ * (x * y) + W.b₄ * (x + y) + W.b₆

def AbelianHeightsStruct48 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    ∀ (P Q : W.toAffine.Point), P ≠ 0 → Q ≠ 0 → ∀ s t u a b : ℝ,
      s = v (abelianHeightsDef_466 W (P.xRep 0) (Q.xRep 0)) → t = v (abelianHeightsDef_458 W (P.xRep 0) (Q.xRep 0)) →
      u = v (P.xRep 0 - Q.xRep 0) ^ 2 → a = v ((P + Q).xRep 0) → b = v ((P - Q).xRep 0) →
        (∀ r : ℝ, 0 < r → 0 < u → s = r ^ 2 * u → t ≤ r * u → a = r ∧ b = r) ∧
        (∀ r : ℝ, 0 < r → 0 < u → s ≤ r ^ 2 * u → t ≤ r * u → a ≤ r ∧ b ≤ r) ∧
        (0 < u → s * u < t ^ 2 → ({a, b} : Multiset ℝ) = {t / u, s / t}) ∧
        (u = 0 → 0 < t → ({a, b} : Multiset ℝ) = {1, s / t}) ∧
        (0 < s → t ≤ s → u ≤ s → 1 ≤ a ∧ 1 ≤ b)

def IsAbelianHeightsPropPred34 {K : Type} [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    (P Q : W.toAffine.Point) : Prop :=
  ({abelianHeightsDef_714 v W (P + Q), abelianHeightsDef_714 v W (P - Q)} : Multiset ℝ) =
    {min (abelianHeightsDef_714 v W P) (abelianHeightsDef_714 v W Q) / max (abelianHeightsDef_714 v W P) (abelianHeightsDef_714 v W Q),
      max (abelianHeightsDef_714 v W P * abelianHeightsDef_714 v W Q)
        (v W.b₈ / (abelianHeightsDef_714 v W P * abelianHeightsDef_714 v W Q))}

def AbelianHeightsStruct140 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    IsAbelianHeightsNeZeroPred68 v W → ∀ P Q : W.toAffine.Point, 1 ≤ v (P.xRep 0) → v (Q.xRep 0) < 1 →
      IsAbelianHeightsPropPred34 v W P Q

def AbelianHeightsStruct98 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    IsAbelianHeightsNeZeroPred68 v W → ∀ P Q : W.toAffine.Point, v (P.xRep 0) < 1 → v (Q.xRep 0) ≤ √(v W.b₈) →
      IsAbelianHeightsPropPred34 v W P Q

def AbelianHeightsStruct200 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    IsAbelianHeightsNeZeroPred68 v W → ∀ P Q : W.toAffine.Point, √(v W.b₈) < v (Q.xRep 0) →
      v (Q.xRep 0) ≤ v (P.xRep 0) → v (P.xRep 0) < 1 → IsAbelianHeightsPropPred34 v W P Q

def IsAbelianHeightsEqPred846 : Prop := AbelianHeightsStruct48 → AbelianHeightsStruct140

def IsAbelianHeightsEqPred256 : Prop := AbelianHeightsStruct48 → AbelianHeightsStruct98

def IsAbelianHeightsEqPred628 : Prop := AbelianHeightsStruct48 → AbelianHeightsStruct200

def IsAbelianHeightsEqPred616 : Prop := AbelianHeightsStruct140 → AbelianHeightsStruct98 → AbelianHeightsStruct200 → AbelianHeightsStruct120

def IsPrimeAbsSumEqZeroPred : Prop :=
  ∀ (n : ℝ) (p : ℕ) (i : ℕ → ℝ), 0 < n → p.Prime → 3 ≤ p → i 0 = 0 → i p = 0 → 0 ≤ i 1 →
    i 1 ≤ n / 2 → (∀ k, ({i (k + 2), i k} : Multiset ℝ) =
      {|i (k + 1) - i 1|, min (i (k + 1) + i 1) (n - (i (k + 1) + i 1))}) →
      (∀ k, i k = 0) ∨ ((∀ k ∈ Finset.Ico 1 p, 0 < i k ∧ i k < n / 2) ∧
        4 * p * ∑ k ∈ Finset.Ico 1 p, i k = ((p : ℝ) ^ 2 - 1) * n)

def IsPrimeProdLePred4 : Prop :=
  ∀ (β : ℝ) (p : ℕ) (f : ℕ → ℝ), 0 < β → β < 1 → p.Prime → 3 ≤ p → f 0 = 1 → f p = 1 →
    (∀ k, √β ≤ f k ∧ f k ≤ 1) → (∀ k, ({f (k + 2), f k} : Multiset ℝ) =
      {min (f (k + 1)) (f 1) / max (f (k + 1)) (f 1),
        max (f (k + 1) * f 1) (β / (f (k + 1) * f 1))}) →
      (∀ k, f k = 1) ∨ ((∀ k ∈ Finset.Ico 1 p, √β < f k ∧ f k < 1) ∧
        (∏ k ∈ Finset.Ico 1 p, f k) ^ (4 * p) = β ^ (p ^ 2 - 1))

def IsAbelianHeightsEqPred1166 : Prop := IsPrimeAbsSumEqZeroPred → IsPrimeProdLePred4

def IsAbelianHeightsEqPred1142 : Prop := AbelianHeightsStruct120 → IsPrimeProdLePred4 → PrimeStruct144

def IsAbelianHeightsEqPred752 : Prop :=
  ∀ (F K K' : Type) [Field F] [Field K] [Field K'] [Algebra F K] [Algebra F K']
    (W : WeierstrassCurve F) (f : K →ₐ[F] K') (p : ℕ) (T : (W.baseChange K).toAffine.Point),
      abelianHeightsDef_502 (W.baseChange K') p (Affine.Point.map (W' := W) f T) =
        f (abelianHeightsDef_502 (W.baseChange K) p T)

def PrimeStruct110 : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (C : VariableChange K),
    ∃ e : (C • W).toAffine.Point ≃+ W.toAffine.Point, ∀ (p : ℕ) (T : (C • W).toAffine.Point),
      p.Prime → addOrderOf T = p → abelianHeightsDef_502 W p (e T) = abelianHeightsDef_502 (C • W) p T

def IsAbelianHeightsEqPred406 : Prop := AbelianHeightsStruct228 → PrimeStruct110

def PrimeStruct128 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K), IsNonarchimedean v → W.Δ ≠ 0 →
    ∀ (p : ℕ) (T : W.toAffine.Point), p.Prime → 3 ≤ p → addOrderOf T = p →
      (v (jInv W) ≤ 1 → v 6 ^ (12 * (p - 1)) ≤ v (abelianHeightsDef_502 W p T)) ∧
      (1 < v (jInv W) → v (jInv W) ^ (p - 1) ≤ v (abelianHeightsDef_502 W p T) ∨
        v (abelianHeightsDef_502 W p T) ^ p * v (jInv W) ^ (p - 1) = 1)

def IsAbelianHeightsEqPred174 : Prop := PrimeStruct110 → PrimeStruct144 → PrimeStruct96 → PrimeStruct128

def PrimeSpectrumStruct12 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)),
    ∃ (v : AbsoluteValue (AlgebraicClosure F) ℝ) (q : ℝ), IsNonarchimedean v ∧ 1 < q ∧
      ∀ x : F, x ≠ 0 → v (algebraMap F (AlgebraicClosure F) x) = q ^ (-valPrimeSpectrumDef_6 w x)

def IsPrimeSpectrumPropPred {F : Type} [Field F] [NumberField F] (p : ℕ) (j ρ : F)
    (w : HeightOneSpectrum (𝓞 F)) : Prop :=
  (0 ≤ valPrimeSpectrumDef_6 w j → valPrimeSpectrumDef_6 w ρ ≤ 12 * (p - 1) * valPrimeSpectrumDef_6 w (6 : F)) ∧
  (valPrimeSpectrumDef_6 w j < 0 → valPrimeSpectrumDef_6 w ρ ≤ (p - 1) * valPrimeSpectrumDef_6 w j ∨ p * valPrimeSpectrumDef_6 w ρ = -(p - 1) * valPrimeSpectrumDef_6 w j)

def PrimeStruct52 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : SchemesCurvesStruct92 W)
    (ρ : F), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    algebraMap F (AlgebraicClosure F) ρ = abelianHeightsDef_502 (W.baseChange (AlgebraicClosure F)) p T →
      ρ ≠ 0 ∧ ∀ w, IsPrimeSpectrumPropPred p (jInv W) ρ w

def IsAbelianHeightsEqPred718 : Prop := PrimeSpectrumStruct12 → PrimeStruct96 → PrimeStruct128 → PrimeStruct52

def IsAbelianHeightsEqPred562 : Prop := IsAbelianHeightsEqPred752 → PrimeStruct52 → PrimeSpectrumPrimeStruct4

end Corollaries
