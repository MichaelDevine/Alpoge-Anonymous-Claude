import Proofs.AbelianHeights.HeightTransferConvexMeasureInc

namespace Arithmetic2.ProjectiveHeights

open MvPolynomial NumberField Module Height V.SchemeSetting V.EffectiveForm HeightTransfer

def IsAbelianHeightsEqZeroPred2 (G : ℕ → ℕ) : Prop := ∀ (g t M N : ℕ) (π : Fin (N + 1) → Fin (M + 1)) (L : Type) [Field L] [CharZero L]
  (Y : Fin (M + 1) → L) (F : Type) [Field F] [NumberField F] (j : F →+* L) (y : Fin (N + 1) → F), M ≤ g → N ≤ g →
  t ≤ g → π 0 = 0 → Y 0 = 1 → j ∘ y = Y ∘ π →
  (∀ (K : Type) [Field K] [CharZero K] (Z : Fin (M + 1) → K), Specialises Z Y →
    (∀ P, Bounded2 g P → aeval Y P = 0 → aeval Z P = 0) → ∀ (X : ConvexMeasureIncNs N) (ι : X.K →+* K), ι ∘ X.x = Z ∘ π → t ≤ X.n →
      IsGeneralType ℚ X.K X.n) →
  (∀ c : Fin t → Fin (N + 1), Exceptional (G g) (y ∘ c)) ∨
    logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def TensorLiouvilleNs8 : Prop := IsAbelianHeightsEqZeroPred2 fun g => ack 21 (g + 5)

end Arithmetic2.ProjectiveHeights
