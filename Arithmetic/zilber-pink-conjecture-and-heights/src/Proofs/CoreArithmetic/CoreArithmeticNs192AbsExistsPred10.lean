import Proofs.MatrixLinear.MatrixLinearNs2372ArtinGaloisNs1088
import Proofs.CoreArithmetic.ConvexMeasureNs1588Closed2

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs192
open Matrix Complex CoreArithmeticNs192.ConvexMeasureNs1588
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 IsMultiplicativeSpectrumPoint arithmeticAction den IsSubmoduleEqPred8 submoduleDef_216 IsAbsExistsPred6)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def IsAbsExistsPred10 {A G : Type} [Group G] (a : G → A → A) (Γ : Subgroup G) (W : Set A) : Set A :=
  {τ | ∃ γ ∈ Γ, ∃ τ' ∈ W, τ = a γ τ'}

variable {g : ℕ}

def ComplexAnalyticNs154 (D : Set (ArtinGaloisNs1088 g)) (f : ArtinGaloisNs1088 g → ℂ) : Prop :=
  DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => f (Matrix.of τ)) {τ | Matrix.of τ ∈ D}

def MatrixLinearNs1586 (𝔥 : LieSubalgebra ℚ (AbelianHeightsNs14 g ℚ)) (u : AbelianHeightsNs14 g ℝ) : Prop :=
  ∀ A ∈ 𝔥, ∃ B ∈ 𝔥, u * A.map (Rat.cast : ℚ → ℝ) = B.map (Rat.cast : ℚ → ℝ) * u

section
variable (𝔥 : LieSubalgebra ℚ (AbelianHeightsNs14 g ℚ)) {G : Type} [Group G] (a : G → ArtinGaloisNs1088 g → ArtinGaloisNs1088 g) (j : G → ArtinGaloisNs1088 g → ℂ) (w : ℕ)

def CoreArithmeticNs42 (γ : G) (δ : IsMultiplicativeSpectrumPoint g) : Prop := ∀ τ ∈ IsAbsExistsPred6 𝔥, a γ τ = arithmeticAction δ.1 τ ∧ j γ τ = (den δ.1 τ).det ^ w

structure SchemesCurvesNs262 : Prop where
  sp : ∀ A ∈ 𝔥, Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A = 0
  ne : (IsAbsExistsPred6 𝔥).Nonempty
  pos : 0 < w
  mul : ∀ τ ∈ IsAbsExistsPred6 𝔥, a 1 τ = τ ∧ ∀ γ, a γ τ ∈ IsAbsExistsPred6 𝔥 ∧
    ∀ δ, a (δ * γ) τ = a δ (a γ τ) ∧ j (δ * γ) τ = j δ (a γ τ) * j γ τ
  artin_galois_prop_lem_1672 : ∀ γ, ComplexAnalyticNs154 (IsAbsExistsPred6 𝔥) (j γ) ∧ ∀ p q, ComplexAnalyticNs154 (IsAbsExistsPred6 𝔥) fun τ => a γ τ p q
  rat : ∀ γ, ∃ (φ : 𝔥 ≃ₗ⁅ℚ⁆ 𝔥) (ψ : AbelianHeightsNs14 g ℝ →ₗ[ℝ] AbelianHeightsNs14 g ℝ),
    (∀ A : 𝔥, ψ (A.1.map (Rat.cast : ℚ → ℝ)) = (φ A).1.map (Rat.cast : ℚ → ℝ)) ∧
      ∀ τ ∈ IsAbsExistsPred6 𝔥, ∀ Y, IsSubmoduleEqPred8 τ Y → IsSubmoduleEqPred8 (a γ τ) (ψ Y)
  threeSiteGhzOrWittVar : ∀ γ, ∀ τ ∈ IsAbsExistsPred6 𝔥, ‖j γ τ‖ ^ 2 * ((a γ τ).map im).det ^ w = (τ.map im).det ^ w
  arith : ∃ (G₀ : Subgroup G) (N : ℕ), G₀.Normal ∧ G₀.FiniteIndex ∧ 0 < N ∧ (∀ γ ∈ G₀, ∃ δ, CoreArithmeticNs42 𝔥 a j w γ δ) ∧
    ∀ δ : IsMultiplicativeSpectrumPoint g, (∀ p q, (N : ℤ) ∣ (δ.1 - 1) p q) → MatrixLinearNs1586 𝔥 (δ.1.map (Int.cast : ℤ → ℝ)) → ∃ γ ∈ G₀, CoreArithmeticNs42 𝔥 a j w γ δ

structure IsForm (Γ : Subgroup G) (k : ℕ) (f : ArtinGaloisNs1088 g → ℂ) : Prop where
  holo : ComplexAnalyticNs154 (IsAbsExistsPred6 𝔥) f
  inv : ∀ γ ∈ Γ, ∀ τ ∈ IsAbsExistsPred6 𝔥, f (a γ τ) = j γ τ ^ k * f τ
  submodule_mem_lem_284 : ∃ (C : ℝ) (n : ℕ), ∀ τ ∈ IsAbsExistsPred6 𝔥, ∀ Y, IsSubmoduleEqPred8 τ Y →
    ‖f τ‖ ^ 2 * (τ.map im).det ^ (w * k) ≤ C * (1 + (Yᵀ * Y).trace) ^ n

def forms (Γ : Subgroup G) : Set (ArtinGaloisNs1088 g → ℂ) := {f | ∃ k, IsForm 𝔥 a j w Γ k f}

def WittSubspaceNs904 (Γ : Subgroup G) (S : Set (ArtinGaloisNs1088 g)) : Prop := ∃ 𝔨 ≤ 𝔥, (IsAbsExistsPred6 𝔨).Nonempty ∧ S = IsAbsExistsPred10 a Γ (IsAbsExistsPred6 𝔨)

end

def Quantitative : Prop := ∀ (g : ℕ) (𝔥 : LieSubalgebra ℚ (AbelianHeightsNs14 g ℚ)) (G : Type) [Group G] (a : G → ArtinGaloisNs1088 g → ArtinGaloisNs1088 g)
  (j : G → ArtinGaloisNs1088 g → ℂ) (w : ℕ), SchemesCurvesNs262 𝔥 a j w → ∀ τ ∈ IsAbsExistsPred6 𝔥, ∀ Y, IsSubmoduleEqPred8 τ Y →
    ZilberPinkHolds (IsAbsExistsPred6 𝔥) (forms 𝔥 a j w ⊤) (WittSubspaceNs904 𝔥 a ⊤) (fun p q => ∃ γ, q = a γ p)
      (Module.finrank ℝ ↥(submoduleDef_216 (𝔥 : Set (AbelianHeightsNs14 g ℚ)) ⊓
        LinearMap.ker (LinearMap.mulLeft ℝ Y + LinearMap.mulRight ℝ Y)) / 2)

def coreArithmeticDef_2830 (u : AbelianHeightsNs14 g ℝ) (τ : ArtinGaloisNs1088 g) : ArtinGaloisNs1088 g := (u.map ofReal).toBlocks₂₁ * τ + (u.map ofReal).toBlocks₂₂
def convexMeasureDef_382 (u : AbelianHeightsNs14 g ℝ) (τ : ArtinGaloisNs1088 g) : ArtinGaloisNs1088 g := ((u.map ofReal).toBlocks₁₁ * τ + (u.map ofReal).toBlocks₁₂) * (coreArithmeticDef_2830 u τ)⁻¹

def IsCoreArithmeticExistsPred230 : Prop := ∀ (g : ℕ) (𝔥 : LieSubalgebra ℚ (AbelianHeightsNs14 g ℚ)) (Γ : Subgroup (symplecticGroup (Fin g) ℝ)),
  (∀ A ∈ 𝔥, Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A = 0) → (IsAbsExistsPred6 𝔥).Nonempty → (∀ u ∈ Γ, MatrixLinearNs1586 𝔥 u.1) →
  (∃ F : Finset Γ, ∀ u : Γ, ∃ v ∈ F, ∃ δ : IsMultiplicativeSpectrumPoint g, (u * v⁻¹).1.1 = δ.1.map (Int.cast : ℤ → ℝ)) →
  (∃ N : ℕ, 0 < N ∧ ∀ δ : IsMultiplicativeSpectrumPoint g, (∀ p q, (N : ℤ) ∣ (δ.1 - 1) p q) → MatrixLinearNs1586 𝔥 (δ.1.map (Int.cast : ℤ → ℝ)) →
    ∃ u : Γ, u.1.1 = δ.1.map (Int.cast : ℤ → ℝ)) →
  SchemesCurvesNs262 𝔥 (fun u : Γ => convexMeasureDef_382 u.1.1) (fun u τ => (coreArithmeticDef_2830 u.1.1 τ).det) 1

def ZilberPink : Prop := Quantitative ∧ IsCoreArithmeticExistsPred230

end CoreArithmeticNs192
