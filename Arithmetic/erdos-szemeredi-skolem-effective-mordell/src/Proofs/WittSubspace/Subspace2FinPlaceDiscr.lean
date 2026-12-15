module
public import Proofs.WittSubspace.Subspace2MatrixMatrix218

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

variable {F : Type} [Field F] [NumberField F]

def finPlaceDiscrLogDef_2 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : ℝ :=
  1 + Real.log |(discr F : ℝ)| + Real.log (matrixMatrixDef_218 B)

def finPlaceIdealNormIdealDef_10 {N : ℕ} (T : Finset (FinitePlace F)) (a : FinitePlace F → Fin N → ℕ) : ℝ :=
  ∑ v ∈ T, (((∑ i, a v i) - 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)

def idealNormIdealLogDef {N : ℕ} (T : Finset (FinitePlace F)) (a : FinitePlace F → Fin N → ℕ) : ℝ :=
  ∑ v ∈ T, ((∑ i, a v i : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)

def IsInfPlaceFinPlaceFinrankNeZeroPred (IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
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
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → affineHeight ξ ≤ J / ((u : ℝ) + 1)

def IsInfPlaceFinPlaceFinrankNeZeroPred14 (IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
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
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → affineHeight ξ ≤ J / ((u : ℝ) + 1)

def kappa30 (IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  IsArtinGaloisEqPred2136 N q d t u + (u + 1) + 6 * d ^ 2 * N ^ 2

def IsWittSubspaceEqPred540 : Prop := ∀ IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, IsInfPlaceFinPlaceFinrankNeZeroPred14 IsArtinGaloisEqPred2136 → IsInfPlaceFinPlaceFinrankNeZeroPred (kappa30 IsArtinGaloisEqPred2136)

def IsWittSubspaceLePred32 {N : ℕ} (r : ℕ) (a : Fin N → ℕ) : ℕ :=
  if Finset.univ.sup a ≤ r ^ 2 then 1 else Finset.univ.sup a / r

def wittSubspaceDef_778 {N : ℕ} (r : ℕ) (a : Fin N → ℕ) (i : Fin N) : ℕ := a i / IsWittSubspaceLePred32 r a

def IsSumLePred40 : Prop :=
  ∀ (N r : ℕ) (a : Fin N → ℕ), 2 ≤ r →
    (∀ i, wittSubspaceDef_778 r a i ≤ r ^ 2) ∧
    ((∑ i, a i : ℕ) : ℝ) - 1 - ((N : ℝ) + 1) * (∑ i, a i : ℕ) / r ≤
      (IsWittSubspaceLePred32 r a : ℝ) * (((∑ i, wittSubspaceDef_778 r a i : ℕ) : ℝ) - 1) ∧
    1 ≤ IsWittSubspaceLePred32 r a ∧ (1 ≤ ∑ i, a i → IsWittSubspaceLePred32 r a ≤ ∑ i, a i)

def wittSubspaceDef_384 (IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  IsArtinGaloisEqPred2136 N q d (2 * t + 1) u + 2 * (t + 1)

def IsWittSubspaceEqPred552 : Prop := ∀ IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, IsInfPlaceFinPlaceFinrankNeZeroPred IsArtinGaloisEqPred2136 → IsInfPlaceFinPlaceFinrankNeZeroPred6 (wittSubspaceDef_384 IsArtinGaloisEqPred2136)

def IsSumLePred92 : Prop :=
  ∀ (N d r : ℕ) (l s₃ Δ J : ℝ) (ι : Type) [Fintype ι] (a : ι → Fin N → ℕ) (matrixLinearDef_900 : ι → ℝ), 2 ≤ r →
    0 ≤ l → 0 ≤ s₃ → 0 < Δ → 0 ≤ J → (∀ P, 0 ≤ matrixLinearDef_900 P) → 24 * (N : ℝ) * (N + 1) ≤ Δ * r →
    ∑ P, ((∑ i, a P i : ℕ) : ℝ) * matrixLinearDef_900 P ≤ 6 * (d : ℝ) * N * J →
    l * ∑ P, (((∑ i, a P i : ℕ) : ℝ) - 1) * matrixLinearDef_900 P - l * d * Δ * J / 4 - 6 * (d : ℝ) * N * s₃ * J ≤
      ∑ P, max 0 (l * (((∑ i, wittSubspaceDef_778 r (a P) i : ℕ) : ℝ) - 1) - s₃) * (IsWittSubspaceLePred32 r (a P) : ℝ) * matrixLinearDef_900 P

end Arithmetic2.Roth.Subspace2
