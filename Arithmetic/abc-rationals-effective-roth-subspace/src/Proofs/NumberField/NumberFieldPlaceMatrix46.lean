import Proofs.MvPolynomial.MvpolyMatrixDet177
import Proofs.NumberField.NumberFieldMvpolyFinrank128
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField aux_sym_5167

def aux_sym_1329 (d : ℕ) : ℕ := 16 * (d + 1) ^ 2

def numberFieldLogDef_27 (F : Type) [Field F] [NumberField F] (d : ℕ) : ℝ :=
  (aux_sym_1329 d : ℝ) * (1 + Real.log |(discr F : ℝ)|)

def aux_sym_3289 {R : Type} [CommRing R] {N : ℕ} (y : Fin (N - 1) → Fin N → R) (j : Fin N) : R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (auxDef_7887 j i))

def numberFieldPlaceFinrankDef_37 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ x : InfinitePlace F → ℝ, (∀ w, 0 ≤ x w) → ∃ θ : 𝓞 F, ∀ w : InfinitePlace F, |w (θ :
      F) - x w| ≤ Real.exp (numberFieldLogDef_27 F d)

def numberFieldPlaceFinrankDef_50 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ x : F, ∃ β : 𝓞 F, ∀ w : InfinitePlace F, w (x - (β : F)) ≤ Real.exp (numberFieldLogDef_27 F d)

def numberFieldPlaceFinrankDef_20 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ U : Ideal (𝓞 F), U ≠ ⊥ → ∃ u ∈ U, u ≠ 0 ∧
    ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (numberFieldLogDef_27 F d) * (Ideal.absNorm U : ℝ) ^ ((1 : ℝ) / d)

def numberFieldPlaceFinrankDef_49 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : ι → 𝓞 F) (x : ℤ), (∀ g, V g ≠ 0) → x ≠ 0 →
    (∀ v : FinitePlace F, ∃ g, v ((x : 𝓞 F) : F) ≤ v ((∏ g' ∈ Finset.univ.erase g, V g' : 𝓞 F) :
        F)) →
    ∃ A : ι → 𝓞 F, ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, V g' = (x : 𝓞 F) ∧
      ∀ g, aux_sym_349.aux_sym_2211 (A g) ≤ ((d : ℝ) + 2) * ∑ g', aux_sym_349.aux_sym_2211 (V g') + aux_sym_5167.aux_sym_17 x + ((Fintype.card ι : ℝ) +
          1) * numberFieldLogDef_27 F d

def linIndepDef_11 : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F], 2 ≤ N → ∀ y : Fin (N - 1) → Fin N → F, LinearIndependent F y →
  ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ y b = 0) → ∃ μ : F, μ ≠ 0 ∧ ∀ j, aux_sym_3289 y j = μ * ξ j

def numberFieldDef_111 : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F], 2 ≤ N → ∀ ξ : Fin N → F, ξ ≠ 0 →
    ∃ j₁ j₂ : Fin N, j₁ ≠ j₂ ∧ ξ j₁ ≠ 0 ∧ aux_decl_372 ξ ≤ ((N : ℝ) - 1) * aux_decl_372 (![ξ j₁, ξ j₂] : Fin 2 → F)

def numberFieldFinrankNormDef_11 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ ξ₁ ξ₂ : 𝓞 F, ξ₁ ≠ 0 →
    ∃ (a cc g s₀ t₀ : 𝓞 F) (M₀ : ℤ) (aux_sym_4775 : ℕ), aux_sym_4775 ≤ d ∧ M₀ ≠ 0 ∧ aux_sym_5167.aux_sym_17 M₀ ≤ numberFieldLogDef_27 F d ∧
      (M₀ : 𝓞 F) * ξ₁ = g * a ∧ (M₀ : 𝓞 F) * (ξ₂ + (aux_sym_4775 : 𝓞 F) * ξ₁) = g * cc ∧
      s₀ * a + t₀ * cc = (M₀ : 𝓞 F) ∧ cc ≠ 0 ∧
      (∀ x ∈ [a, cc, s₀, t₀], aux_sym_349.aux_sym_2211 x ≤ aux_decl_372 (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) + numberFieldLogDef_27 F d) ∧
      aux_sym_349.aux_sym_2211 g ≤ max (aux_sym_349.aux_sym_2211 ξ₁) (aux_sym_349.aux_sym_2211 ξ₂) + numberFieldLogDef_27 F d ∧
      (d : ℝ) * aux_decl_372 (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) - numberFieldLogDef_27 F d ≤ Real.log |(Algebra.norm ℤ cc
          : ℝ)|

def numberFieldPlaceFinrankDef_25 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ x : 𝓞 F,
    aux_sym_5167.aux_sym_17 (Algebra.norm ℤ x) ≤ (d : ℝ) * aux_sym_349.aux_sym_2211 x ∧
    (x ≠ 0 → ∀ w : InfinitePlace F, -(((d : ℝ) - 1) * aux_sym_349.aux_sym_2211 x) ≤ Real.log (w (x : F)))

end aux_sym_4781.AuxNs4098
