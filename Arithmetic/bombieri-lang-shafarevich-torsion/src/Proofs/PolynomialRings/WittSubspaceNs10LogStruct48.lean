import Proofs.WittSubspace.WittSubspaceNs10WittSubspaceStruct70

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville MvPolynomial NumberField WittSubspaceNs70

def LogStruct48 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ)
    (U V : Fin s → 𝓞 F), 0 < J → Real.log (9 * finrankExpDef_2 F) ≤ J / 4 →
    (∀ l, logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, logHeightFinrankDef_2 (U j) ≤ logHeightFinrankDef_2 (z (u j)) + Real.log (9 * finrankExpDef_2 F) ∧
      logHeightFinrankDef_2 (V j) ≤ logHeightFinrankDef_2 (z (u j)) + Real.log (9 * finrankExpDef_2 F)) →
    ∀ l, logHeightFinrankDef_2 (mvpolyPolyDef_1106 z U V l) ≤ wittSubspaceDef_492 τ l * (2 * J) ∧ wittSubspaceDef_492 τ l ≤ 1 / 4

def MvpolyPolyStruct178 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (s k Q Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (U V m : Fin s → 𝓞 F), 1 ≤ k → Q' ≤ Q → 0 < J →
    (∀ i, IsMvpolyPolySubmoduleLePred6 k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j : Fin s, m j * z (u j) = U j * V j ∧ (Q' : ℝ) * logHeightFinrankDef_2 (m j) ≤ 2 * J) →
    ∀ i, IsMvpolyPolySubmoduleLePred6 (wittSubspaceDef_442 k) Q' (2 * J) (mvpolyPolyMvpolyDef_82 ρ u m i) ∧ eval (mvpolyPolyDef_1106 z U V) (mvpolyPolyMvpolyDef_82 ρ u m i) = 0

def LogNormStruct6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s k : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ)
    (γ : ℕ → ℝ) (M : 𝓞 F) (U V m : Fin s → 𝓞 F), 1 ≤ k → s ≤ k → 0 < J →
    k * Real.log (9 * finrankExpDef_2 F ^ 2) ≤ J →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm (z (u j)) / J)) →
    M ≠ 0 → logNorm M ≤ k * J →
    (∀ j : Fin s, m j ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U j : F) ≤ 3 * ‖φ (U j)‖) ∧
      logNorm (z (u j)) ≤ logNorm (U j) ∧ logNorm (m j) ≤ Real.log (9 * finrankExpDef_2 F ^ 2)) →
    (∀ j < s, g j ≤ wittSubspaceDef_442 k ∧
      (∀ φ : F →+* ℂ, house ((mvpolyPolyDef_1106 z U V (IsWittSubspaceLtPred54 u s j) : 𝓞 F) : F) ≤
        3 * ‖φ ((mvpolyPolyDef_1106 z U V (IsWittSubspaceLtPred54 u s j) : 𝓞 F) : F)‖) ∧
      0 ≤ γ j / 2 ∧ γ j / 2 + 1 / (wittSubspaceDef_442 k : ℝ) ≤ g j * (logNorm (mvpolyPolyDef_1106 z U V (IsWittSubspaceLtPred54 u s j)) / (2 * J))) ∧
    M * ∏ j, m j ≠ 0 ∧ logNorm (M * ∏ j, m j) ≤ (wittSubspaceDef_442 k : ℝ) * (2 * J)

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
