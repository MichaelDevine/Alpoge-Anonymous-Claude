import Proofs.NumberField.NumberFieldPlaceMatrix44
import Proofs.General.Sum12

noncomputable section
namespace aux_sym_4781.AuxNs4098.AuxNs2724
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField

def numberFieldPlaceMatrixDef_15 (aux_sym_10419 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (h_step_14247 : InfinitePlace F → Fin q) (aux_sym_5389 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) →
    (∀ w i b, w (sumDef_149 B (h_step_14247 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (sumDef_149 B (aux_sym_5389 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - placeIdealLogDef_5 T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (aux_sym_10419 N q d t u : ℝ) * matrixLogDef_2 B ≤ J →
    (auxDef_6751 N q t : ℝ) * Real.log (placeIdealFinsetDef T) ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → aux_decl_372 ξ ≤
        J / ((u : ℝ) + 1)

def numberFieldPlaceMatrixDef_3 (aux_sym_10419 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (h_step_14247 : InfinitePlace F → Fin q) (aux_sym_5389 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) →
    (∀ f i, ∃ b, sumDef_149 B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    placeIdealLogDef_2 T a ≤ 6 * (d : ℝ) * N * J →
    (∀ w i b, w (sumDef_149 B (h_step_14247 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (sumDef_149 B (aux_sym_5389 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - placeIdealLogDef_5 T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (aux_sym_10419 N q d t u : ℝ) * matrixLogDef_2 B ≤ J →
    (auxDef_6751 N q t : ℝ) * Real.log (placeIdealFinsetDef T) ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → aux_decl_372 ξ ≤
        J / ((u : ℝ) + 1)

def auxDef_4965 : Prop := ∀ aux_sym_10419 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, numberFieldPlaceMatrixDef_3 aux_sym_10419 → numberFieldPlaceMatrixDef_15 (aux_decl_882 aux_sym_10419)

def auxDef_8782 (aux_sym_10419 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  auxDef_4530 aux_sym_10419 N q d t u + auxDef_6751 N q (2 * t + 1)

def auxDef_10088 : Prop := ∀ aux_sym_10419 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, numberFieldPlaceMatrixDef_15 aux_sym_10419 → numberFieldPlaceMatrixDef_5 (auxDef_8782 aux_sym_10419)

end aux_sym_4781.AuxNs4098.AuxNs2724
