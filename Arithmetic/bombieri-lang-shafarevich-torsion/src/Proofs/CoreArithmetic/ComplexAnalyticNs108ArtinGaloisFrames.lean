import Proofs.ArtinGalois.MatrixLinearNs2372ArtinGalois1040

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix
variable {g : ℕ}

abbrev ArtinGaloisFramesNs (g : ℕ) := artinGaloisDef_1040 g → ℤ
def coreArithmeticDef_62 (a b : ArtinGaloisFramesNs g) : ℤ := a ⬝ᵥ J (Fin g) ℤ *ᵥ b
def coreArithmeticDef_20 (m : artinGaloisDef_1040 g → Fin 2) : ArtinGaloisFramesNs g := fun i => ((m i : ℕ) : ℤ)
def sumDef_8 (n : ArtinGaloisFramesNs g) : ℤ := ∑ j, n (.inl j) * n (.inr j)

structure WittSubspaceNs1120 {F : Type} [CommRing F] (h : ℤ) (ζ : ℤ → F) (u : ArtinGaloisFramesNs g → F) : Prop where
  z0 : ζ 0 = 1
  core_arithmetic_le_lem_4540 : ∀ a b, ζ (a + b) = ζ a * ζ b
  prop_fld_1124 : ζ (4 * h ^ 2) = -1
  even : ∀ a, u (-a) = u a
  convex_measure_exists_lem_240 : ∀ a n, u (a + (2 * h) • n) = ζ (4 * h ^ 2 * sumDef_8 n + 2 * h * coreArithmeticDef_62 n a) * u a
  core_arithmetic_prop_of_sum_lem_62 : ∃ s : (artinGaloisDef_1040 g → Fin 2) → ℤ, ∀ a b c d y : ArtinGaloisFramesNs g, a + b + c + d + (2 : ℤ) • y = 0 →
    2 ^ g * (u a * u b * u c * u d) = ∑ m : artinGaloisDef_1040 g → Fin 2, ζ (4 * h ^ 2 * s m + 2 * h * coreArithmeticDef_62 y (coreArithmeticDef_20 m)) *
      (u (a + y + h • coreArithmeticDef_20 m) * u (b + y + h • coreArithmeticDef_20 m) * u (c + y + h • coreArithmeticDef_20 m) * u (d + y + h • coreArithmeticDef_20 m))
def PolynomialRingsNs300 {F : Type} [CommRing F] (h : ℤ) (u : ArtinGaloisFramesNs g → F) : Prop := ∀ a, ∃ m : ArtinGaloisFramesNs g, u (a + h • m) ≠ 0
def MatrixLinearNs120 {F : Type} [CommRing F] (l : ℤ) (ζ : ℤ → F) : Prop := ∀ n : ℤ, ζ (32 * l * n) = 1 → l ∣ n
def coreArithmeticDef_2886 (h : ℕ) (n : ℤ) : ℂ := ex (n / (8 * h ^ 2))
def coreArithmeticDef_854 (h : ℕ) (τ : ArtinGaloisNs1088 g) (a : ArtinGaloisFramesNs g) : ℂ := mvpolyPolyDef_720 τ fun i => (a i : ℚ) / (2 * h)
def IsCoreArithmeticLtPred76 : Prop := ∀ g (h : ℕ), 0 < h → ∀ τ ∈ absDef_314 g, WittSubspaceNs1120 h (coreArithmeticDef_2886 h) (coreArithmeticDef_854 h τ) ∧ PolynomialRingsNs300 h (coreArithmeticDef_854 h τ)

section
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ]
def Top (v : Valuation F Γ) (h : ℤ) (u : ArtinGaloisFramesNs g → F) (a : ArtinGaloisFramesNs g) : Prop := ∀ m : ArtinGaloisFramesNs g, v (u (a + h • m)) ≤ v (u a)
def CoreArithmeticNs3170 (v : Valuation F Γ) (l : ℤ) (u : ArtinGaloisFramesNs g → F) : Prop :=
  ∀ c : ArtinGaloisFramesNs g, v (u (l • c)) ≤ 1 ∧ ∃ m : ArtinGaloisFramesNs g, v (u (l • c + (2 * l) • m)) = 1
def IsCoreArithmeticLePred428 (v : Valuation F Γ) (σ : F ≃+* F) : Prop :=
  (∀ a, v (σ a) = v a) ∧ ∀ a, v a ≤ 1 → v (σ a - a) < 1
end

end MatrixLinearNs2372.ComplexAnalyticNs108
