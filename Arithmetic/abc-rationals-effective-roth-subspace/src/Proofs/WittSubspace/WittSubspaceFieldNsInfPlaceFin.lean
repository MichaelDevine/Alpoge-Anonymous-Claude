import Proofs.WittSubspace.Subspace2FinPlaceDiscrPart2
import Proofs.CoreArithmetic.WittSubspaceFieldNsCoreArithmetic2898

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open _root_.NumberField

def IsInfPlaceFinPlaceFinrankNeZeroPred10 (IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (h_eq_hyp_2504 : InfinitePlace F → Fin q) (IsArtinGaloisExistsPred252 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) →
    (∀ w i b, w (finPlaceMatrixSumDef B (h_eq_hyp_2504 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (finPlaceMatrixSumDef B (IsArtinGaloisExistsPred252 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finPlaceIdealNormIdealDef_10 T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (IsArtinGaloisEqPred2136 N q d t u : ℝ) * finPlaceDiscrLogDef_2 B ≤ J →
    (coreArithmeticDef_1408 N q t : ℝ) * Real.log (finPlaceIdealNormIdealDef_4 T) ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → affineHeight ξ ≤
        J / ((u : ℝ) + 1)

def IsInfPlaceFinPlaceFinrankNeZeroPred2 (IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (h_eq_hyp_2504 : InfinitePlace F → Fin q) (IsArtinGaloisExistsPred252 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) →
    (∀ f i, ∃ b, finPlaceMatrixSumDef B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    idealNormIdealLogDef T a ≤ 6 * (d : ℝ) * N * J →
    (∀ w i b, w (finPlaceMatrixSumDef B (h_eq_hyp_2504 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (finPlaceMatrixSumDef B (IsArtinGaloisExistsPred252 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finPlaceIdealNormIdealDef_10 T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (IsArtinGaloisEqPred2136 N q d t u : ℝ) * finPlaceDiscrLogDef_2 B ≤ J →
    (coreArithmeticDef_1408 N q t : ℝ) * Real.log (finPlaceIdealNormIdealDef_4 T) ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → affineHeight ξ ≤
        J / ((u : ℝ) + 1)

def IsWittSubspaceEqPred588 : Prop := ∀ IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, IsInfPlaceFinPlaceFinrankNeZeroPred2 IsArtinGaloisEqPred2136 → IsInfPlaceFinPlaceFinrankNeZeroPred10 (kappa30 IsArtinGaloisEqPred2136)

def wittSubspaceDef_684 (IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  wittSubspaceDef_384 IsArtinGaloisEqPred2136 N q d t u + coreArithmeticDef_1408 N q (2 * t + 1)

def IsWittSubspaceEqPred1140 : Prop := ∀ IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, IsInfPlaceFinPlaceFinrankNeZeroPred10 IsArtinGaloisEqPred2136 → IsInfPlaceFinPlaceFinrankNeZeroPred6 (wittSubspaceDef_684 IsArtinGaloisEqPred2136)

end ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
