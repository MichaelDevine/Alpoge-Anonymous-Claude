module
public import Proofs.AbelianHeights.CorollariesAbelianHeights358
public import Proofs.WittSubspace.CorollariesWittSubspace686

@[expose] public section

namespace Corollaries

open AbcStatement PowerSeries WeierstrassCurve
open scoped Classical

noncomputable abbrev abelianHeightsDef_486 (K : Type) [Field K] (j₀ : ℤ) :
    WeierstrassCurve (LaurentSeries K) :=
  abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries K)

def IsAbelianHeightsPropPred16 {K : Type} [Field K] (p : ℕ) (j₀ : ℤ)
    (T : (abelianHeightsDef_486 K j₀).toAffine.Point) (φ : K⟦X⟧) : Prop :=
  constantCoeff φ = 0 ∧ ∀ μ : ℕ, ∃ g : K⟦X⟧,
    abelianHeightsDef_226 (abelianHeightsDef_486 K j₀) p T - j₀ -
        Polynomial.aeval (jInv (abelianHeightsDef_486 K j₀) - j₀) (trunc μ φ) =
      (jInv (abelianHeightsDef_486 K j₀) - j₀) ^ μ * HahnSeries.ofPowerSeries ℤ K g

def PrimeProdStruct6 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (W : WeierstrassCurve K) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p →
      (wittSubspaceDef_1010 W p T).Δ * (∏ k ∈ Finset.Ico 1 p, twoCubic W ((k • T).xRep 0)) ^ 2 =
        W.Δ ^ p

def PrimeStruct72 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ)
    (T : (abelianHeightsDef_486 K j₀).toAffine.Point) (x₁ : K⟦X⟧), p.Prime → 5 ≤ p →
    addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
      ∃ T₀ : (abelianHeightsDef_358 j₀ (0 : K)).toAffine.Point, addOrderOf T₀ = p ∧
        ∀ k : ℕ, 0 < k → k < p → ∃ x : K⟦X⟧,
          (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K x ∧ constantCoeff x = (k • T₀).xRep 0

def PrimeStruct112 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T₀ : (abelianHeightsDef_358 j₀ (0 : K)).toAffine.Point), p.Prime → 5 ≤ p → IsAbelianHeightsEqZeroPred p j₀ a b l θ →
    addOrderOf T₀ = p → (l • T₀).xRep 0 = abelianHeightsDef_506 j₀ θ (T₀.xRep 0) →
      abelianHeightsDef_226 (abelianHeightsDef_358 j₀ (0 : K)) p T₀ = j₀

def IsAbelianHeightsEqPred906 : Prop := PrimeProdStruct6 → PrimeStruct112

def PrimeStruct114 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (abelianHeightsDef_486 K j₀).toAffine.Point) (x₁ h_step_hyp_49506 : K⟦X⟧), p.Prime → 5 ≤ p →
    IsAbelianHeightsEqZeroPred p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K h_step_hyp_49506 →
    constantCoeff h_step_hyp_49506 = abelianHeightsDef_506 j₀ θ (constantCoeff x₁) →
    (∀ k : ℕ, 0 < k → k < p → ∃ x : K⟦X⟧, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K x) →
      ∃ J : K⟦X⟧, abelianHeightsDef_226 (abelianHeightsDef_486 K j₀) p T = HahnSeries.ofPowerSeries ℤ K J ∧
        rescale (if j₀ = 1728 then -1 else θ) J = J

def IsAbelianHeightsEqPred1032 : Prop :=
  PrimeStruct156 → AbelianHeightsStruct80 → PrimeStruct114

def PrimeStruct152 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (abelianHeightsDef_486 K j₀).toAffine.Point) (x₁ h_step_hyp_49506 : K⟦X⟧), p.Prime → 5 ≤ p →
    IsAbelianHeightsEqZeroPred p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K h_step_hyp_49506 →
    constantCoeff h_step_hyp_49506 = abelianHeightsDef_506 j₀ θ (constantCoeff x₁) →
      ∃ φ : K⟦X⟧, IsAbelianHeightsPropPred16 p j₀ T φ

def IsAbelianHeightsEqPred68 : Prop :=
  PrimeStruct72 → PrimeStruct114 → PrimeStruct112 → PrimeStruct152

def PrimeStruct12 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (abelianHeightsDef_486 K j₀).toAffine.Point) (x₁ h_step_hyp_49506 : K⟦X⟧) (φ : K⟦X⟧), p.Prime → 5 ≤ p →
    IsAbelianHeightsEqZeroPred p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K h_step_hyp_49506 →
    constantCoeff h_step_hyp_49506 = abelianHeightsDef_506 j₀ θ (constantCoeff x₁) → IsAbelianHeightsPropPred16 p j₀ T φ →
      IsAbelianHeightsExistsPred16 p j₀ (coeff 1 φ)

def PrimeStruct160 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (abelianHeightsDef_486 K j₀).toAffine.Point) (x₁ h_step_hyp_49506 : K⟦X⟧) (φ : K⟦X⟧), p.Prime → 5 ≤ p →
    IsAbelianHeightsEqZeroPred p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K h_step_hyp_49506 →
    constantCoeff h_step_hyp_49506 = abelianHeightsDef_506 j₀ θ (constantCoeff x₁) → IsAbelianHeightsPropPred16 p j₀ T φ →
      IsMvpolyPolyCoeffEqZeroPred2 (j₀ : K) (coeff 1 φ) φ

def IsAbelianHeightsEqPred716 : Prop :=
  PrimeStruct152 → PrimeStruct12 → PrimeStruct160 → PrimeStruct130

def IsAbelianHeightsEqPred206 : Prop := PrimeProdStruct4 → PrimeProdStruct6

end Corollaries
