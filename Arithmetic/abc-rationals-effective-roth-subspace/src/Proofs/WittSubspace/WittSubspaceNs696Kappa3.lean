import Proofs.MatrixLinear.WittSubspaceNs696MatrixLinearNs966
import Proofs.MatrixLinear.WittSubspaceNs70FieldArtinGaloisFramesPart2
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open _root_.NumberField Arithmetic2

def kappa3 (d : ℕ) : ℕ := 16 * (d + 1) ^ 2

def discrLogAbsDef_10 (F : Type) [Field F] [NumberField F] (d : ℕ) : ℝ :=
  (kappa3 d : ℝ) * (1 + Real.log |(discr F : ℝ)|)

def mvpolyPolyDef_418 {R : Type} [CommRing R] {N : ℕ} (y : Fin (N - 1) → Fin N → R) (j : Fin N) : R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (IsMatrixLinearLtPred40 j i))

def IsInfPlaceFinrankExpExistsPred6 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ x : InfinitePlace F → ℝ, (∀ w, 0 ≤ x w) → ∃ θ : 𝓞 F, ∀ w : InfinitePlace F, |w (θ :
      F) - x w| ≤ Real.exp (discrLogAbsDef_10 F d)

def IsInfPlaceFinrankExpExistsPred8 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ x : F, ∃ β : 𝓞 F, ∀ w : InfinitePlace F, w (x - (β : F)) ≤ Real.exp (discrLogAbsDef_10 F d)

def IsInfPlaceIdealNormIdealExistsPred : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ U : Ideal (𝓞 F), U ≠ ⊥ → ∃ u ∈ U, u ≠ 0 ∧
    ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (discrLogAbsDef_10 F d) * (Ideal.absNorm U : ℝ) ^ ((1 : ℝ) / d)

def IsFinPlaceFinrankSumExistsPred : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : ι → 𝓞 F) (x : ℤ), (∀ g, V g ≠ 0) → x ≠ 0 →
    (∀ v : FinitePlace F, ∃ g, v ((x : 𝓞 F) : F) ≤ v ((∏ g' ∈ Finset.univ.erase g, V g' : 𝓞 F) :
        F)) →
    ∃ A : ι → 𝓞 F, ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, V g' = (x : 𝓞 F) ∧
      ∀ g, WittSubspaceNs70.logHeightFinrankDef_2 (A g) ≤ ((d : ℝ) + 2) * ∑ g', WittSubspaceNs70.logHeightFinrankDef_2 (V g') + Arithmetic2.artinGaloisDef x + ((Fintype.card ι : ℝ) +
          1) * discrLogAbsDef_10 F d

def IsLinIndepExistsPred18 : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F], 2 ≤ N → ∀ y : Fin (N - 1) → Fin N → F, LinearIndependent F y →
  ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ y b = 0) → ∃ μ : F, μ ≠ 0 ∧ ∀ j, mvpolyPolyDef_418 y j = μ * ξ j

def IsWittSubspaceExistsPred142 : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F], 2 ≤ N → ∀ ξ : Fin N → F, ξ ≠ 0 →
    ∃ j₁ j₂ : Fin N, j₁ ≠ j₂ ∧ ξ j₁ ≠ 0 ∧ affineHeight ξ ≤ ((N : ℝ) - 1) * affineHeight (![ξ j₁, ξ j₂] : Fin 2 → F)

def IsFinrankExistsPred194 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ ξ₁ ξ₂ : 𝓞 F, ξ₁ ≠ 0 →
    ∃ (a cc g s₀ t₀ : 𝓞 F) (M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ), combinatoricsGraphDef_306 ≤ d ∧ M₀ ≠ 0 ∧ Arithmetic2.artinGaloisDef M₀ ≤ discrLogAbsDef_10 F d ∧
      (M₀ : 𝓞 F) * ξ₁ = g * a ∧ (M₀ : 𝓞 F) * (ξ₂ + (combinatoricsGraphDef_306 : 𝓞 F) * ξ₁) = g * cc ∧
      s₀ * a + t₀ * cc = (M₀ : 𝓞 F) ∧ cc ≠ 0 ∧
      (∀ x ∈ [a, cc, s₀, t₀], WittSubspaceNs70.logHeightFinrankDef_2 x ≤ affineHeight (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) + discrLogAbsDef_10 F d) ∧
      WittSubspaceNs70.logHeightFinrankDef_2 g ≤ max (WittSubspaceNs70.logHeightFinrankDef_2 ξ₁) (WittSubspaceNs70.logHeightFinrankDef_2 ξ₂) + discrLogAbsDef_10 F d ∧
      (d : ℝ) * affineHeight (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) - discrLogAbsDef_10 F d ≤ Real.log |(Algebra.norm ℤ cc
          : ℝ)|

def IsInfPlaceFinrankLogNeZeroPred : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ x : 𝓞 F,
    Arithmetic2.artinGaloisDef (Algebra.norm ℤ x) ≤ (d : ℝ) * WittSubspaceNs70.logHeightFinrankDef_2 x ∧
    (x ≠ 0 → ∀ w : InfinitePlace F, -(((d : ℝ) - 1) * WittSubspaceNs70.logHeightFinrankDef_2 x) ≤ Real.log (w (x : F)))

end ExplicitBounds.WittSubspaceNs696
