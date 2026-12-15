module
public import Proofs.AbelianHeights.CorollariesAbelianHeights732

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped Classical

noncomputable def wittSubspaceDef_686 {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : K :=
  ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄)

noncomputable def wittSubspaceDef_488 {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : K :=
  ∑ k ∈ Finset.Ico 1 p,
    (10 * (k • T).xRep 0 ^ 3 + 2 * W.b₂ * (k • T).xRep 0 ^ 2 + 3 * W.b₄ * (k • T).xRep 0 + W.b₆)

noncomputable def wittSubspaceDef_1010 {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : WeierstrassCurve K where
  a₁ := W.a₁
  a₂ := W.a₂
  a₃ := W.a₃
  a₄ := W.a₄ - 5 * wittSubspaceDef_686 W p T / 2
  a₆ := W.a₆ - W.b₂ * wittSubspaceDef_686 W p T / 2 - 7 * wittSubspaceDef_488 W p T / 2

def PrimeProdStruct4 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p →
      (wittSubspaceDef_1010 W p T).Δ * (∏ k ∈ Finset.Ico 1 p, twoCubic W ((k • T).xRep 0)) ^ 2 =
        W.Δ ^ p

def InfPlacePrimeStruct : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p → ∀ k ∈ Finset.Ico 1 p, ∀ v : InfinitePlace L,
      v ((k • T).xRep 0 + W.b₂ / 12) ^ 6 ≤ (p : ℝ) ^ 12 * max (v W.c₄ ^ 3) (v W.c₆ ^ 2)

def FinPlacePrimeStruct2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p → ∀ k ∈ Finset.Ico 1 p, ∀ v : FinitePlace L,
      (v (36 * (p : L) ^ 2) * v ((k • T).xRep 0 + W.b₂ / 12)) ^ 6 ≤ max (v W.c₄ ^ 3) (v W.c₆ ^ 2)

def IsWittSubspaceEqPred1378 : Prop :=
  IsAbelianHeightsExistsPred252 → IsSurjIffPred2 → IsDerivCardProdExistsPred → PrimeProdStruct4

def IsWittSubspaceEqPred132 : Prop :=
  IsAbelianHeightsExistsPred252 → IsSurjIffPred2 → IsNormNeZeroPred2 → InfPlacePrimeStruct

def IsAbelianHeightsEqPred552 : Prop :=
  PrimeProdStruct4 → InfPlacePrimeStruct → FinPlacePrimeStruct2 → PrimeStruct140

end Corollaries
