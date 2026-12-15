module
public import Proofs.WittSubspace.FrameDefsAbs322

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeightsRootsNs.Frame
open Polynomial NumberField Height Module

def IsLogHeightFinrankSeparableExistsPred : Prop := ∀ M : ℕ, 3 ≤ M → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F] (f : F[X]),
  f.Monic → f.natDegree = M → f.Separable → f.eval 0 ≠ 0 → f.eval 1 ≠ 0 → ∀ η : ℝ, logHeightNatDegDef f ≤ η →
    wittSubspaceDef_406 f 0 ≤ η → wittSubspaceDef_406 f 1 ≤ η →
      (∀ i, logHeight₁ (f.coeff i) ≤ A * (finrank ℚ F + η)) ∧
        ∀ t : F, f.eval t ≠ 0 → logHeight₁ t ≤ A * (finrank ℚ F + η + wittSubspaceDef_406 f t)

def IsInfPlaceFinPlaceSeparableExistsPred : Prop := ∀ N a : ℕ, 2 ≤ N → 3 ≤ a * (N - 1) → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (f : F[X]), f.Monic → f.natDegree = a * N → f.Separable → ∀ t y : F, y ^ N = f.eval t → y ≠ 0 →
    (∀ i : Fin (a * N + 4), IsDerivNatDegLtPred f t y i ≠ 0) → (∀ i : Fin (a * N + 4), IsMatrixDerivNatDegLtPred N f t y i ≠ 0) →
      ∃ (p : InfinitePlace F → Fin (a * N + 4)) (q : FinitePlace F → Fin (a * N + 4)),
        (∀ w, ArtinGaloisNs20 N f w → w (IsDerivNatDegLtPred f t y (q w)) = 1) ∧
        MatrixLinearNs108 N (a * N) * wittSubspaceDef_406 f t ≤
          ∑ v : InfinitePlace F, v.mult * Real.log (v (IsMatrixDerivNatDegLtPred N f t y (p v))) +
            ∑ᶠ w : FinitePlace F, Real.log (w (IsMatrixDerivNatDegLtPred N f t y (q w))) + C * finrank ℚ F

def IsDiscrFinrankLogExistsPred40 (𝒟 : Set ℕ) : Prop := ∀ N a : ℕ, 2 ≤ N → 3 ≤ a * (N - 1) → ∃ k : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ f : F[X], f.Monic → f.natDegree = a * N →
    f.Separable → f.eval 0 ≠ 0 → f.eval 1 ≠ 0 → ∀ η : ℝ, logHeightNatDegDef f ≤ η → wittSubspaceDef_406 f 0 ≤ η →
      wittSubspaceDef_406 f 1 ≤ η → ∀ W : Finset F, (∀ t ∈ W, t ∈ IsAbsExistsPred356 N f ∧ η ≤ wittSubspaceDef_406 f t ∧
        C * (1 + Real.log |(discr F : ℝ)|) < wittSubspaceDef_406 f t) → W.card ≤ k

def IsWittSubspaceEqPred214 : Prop := IsLogHeightFinrankSeparableExistsPred → IsInfPlaceFinPlaceSeparableExistsPred → ∀ 𝒟 : Set ℕ, IsWittSubspaceEqPred4 𝒟 → IsDiscrFinrankLogExistsPred40 𝒟

end Arithmetic2.AbelianHeightsRootsNs.Frame
