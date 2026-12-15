module
public import Proofs.WittSubspace.CorollariesAbelianHeights798

@[expose] public section

namespace Corollaries

open Filter Topology

noncomputable def abelianHeightsDef_656 {W : WeierstrassCurve ℚ} (P : W.toAffine.Point) : ℝ :=
  limUnder atTop fun m : ℕ ↦ ((2 ^ m) • P).naiveHeight / 4 ^ m

def IsLogAbsExistsPred4 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    ∀ P : (W.baseChange ℚ).toAffine.Point, ¬ IsOfFinAddOrder P →
      c * Real.log |(W.Δ : ℝ)| ≤ abelianHeightsDef_656 P

def IsAbelianHeightsEqPred482 : Prop := IsAbsExistsPred270 → IsLogAbsExistsPred4

def IsAbelianHeightsExistsPred178 : Prop :=
  ∀ (W : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ),
    ∃ e : W.toAffine.Point ≃+ (C • W).toAffine.Point, ∃ a b : ℚ, a ≠ 0 ∧
      ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
        (h' : (C • W).toAffine.Nonsingular (a * x + b) y'),
        e (.some x y h) = .some (a * x + b) y' h'

def IsLogAbsExistsPred2 : Prop :=
  ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    ∃ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 ∧ IsPrimeDvdPred4 A B ∧
      Real.log |(W.Δ : ℝ)| ≤ Real.log |(wittSubspaceDef_222 A B : ℝ)| + C ∧
      ∃ e : (W.baseChange ℚ).toAffine.Point ≃+ WittSubspaceStruct44 A B, ∃ a b : ℚ, a ≠ 0 ∧
        ∀ (x y : ℚ) (h : (W.baseChange ℚ).toAffine.Nonsingular x y), ∃ (y' : ℚ)
          (h' : (abelianHeightsDef_798 A B).toAffine.Nonsingular (a * x + b) y'),
          e (.some x y h) = .some (a * x + b) y' h'

def IsAbelianHeightsEqPred92 : Prop := IsAbelianHeightsNeZeroPred84 → IsAbelianHeightsExistsPred178 → IsLogAbsExistsPred2

def IsLogHeightAbsExistsPred : Prop :=
  ∀ a b : ℚ, a ≠ 0 → ∃ C : ℝ, ∀ x : ℚ, |Height.logHeight₁ (a * x + b) - Height.logHeight₁ x| ≤ C

def IsAbelianHeightsEqPred116 : Prop :=
  IsWittSubspaceExistsPred290 → IsLogAbsExistsPred2 → IsWittSubspaceEqPred1198 → IsLogHeightAbsExistsPred → IsLogAbsExistsPred4

theorem abelian_heights_prop_lem_544 (hL : IsWittSubspaceEqPred10) (hS : IsAbelianHeightsEqPred92)
    (hM : IsAbelianHeightsNeZeroPred84) (hV : IsAbelianHeightsExistsPred178) (hH : IsWittSubspaceEqPred1198)
    (hA : IsLogHeightAbsExistsPred) (hC : IsAbelianHeightsEqPred116) : IsAbelianHeightsEqPred482 :=
  fun h_eq_hyp_1224 ↦ hC (hL h_eq_hyp_1224) (hS hM hV) hH hA

end Corollaries
