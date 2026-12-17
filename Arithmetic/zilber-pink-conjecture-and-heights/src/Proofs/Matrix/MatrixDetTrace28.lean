import Proofs.Matrix.MatrixDetSubmodule2
import Proofs.Complex.ComplexMod16

set_option autoImplicit false
noncomputable section
namespace AuxNs383
open Matrix Complex AuxNs383.AuxNs4960
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_5458 aux_sym_47 den auxDef_6068 submoduleDef_92 aux_sym_108)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def aux_decl_279 {A G : Type} [Group G] (a : G → A → A) (Γ : Subgroup G) (W : Set A) : Set A :=
  {τ | ∃ γ ∈ Γ, ∃ τ' ∈ W, τ = a γ τ'}

variable {g : ℕ}

def aux_sym_8435 (D : Set (aux_sym_3628 g)) (f : aux_sym_3628 g → ℂ) : Prop :=
  DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => f (Matrix.of τ)) {τ | Matrix.of τ ∈ D}

def AuxStruct196 (𝔥 : LieSubalgebra ℚ (AuxNs196 g ℚ)) (u : AuxNs196 g ℝ) : Prop :=
  ∀ A ∈ 𝔥, ∃ B ∈ 𝔥, u * A.map (Rat.cast : ℚ → ℝ) = B.map (Rat.cast : ℚ → ℝ) * u

section
variable (𝔥 : LieSubalgebra ℚ (AuxNs196 g ℚ)) {G : Type} [Group G] (a : G → aux_sym_3628 g → aux_sym_3628 g) (j : G → aux_sym_3628 g → ℂ) (w : ℕ)

def aux_sym_96 (γ : G) (δ : aux_sym_5458 g) : Prop := ∀ τ ∈ aux_sym_108 𝔥, a γ τ = aux_sym_47 δ.1 τ ∧ j γ τ = (den δ.1 τ).det ^ w

structure aux_sym_2482 : Prop where
  sp : ∀ A ∈ 𝔥, Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A = 0
  ne : (aux_sym_108 𝔥).Nonempty
  pos : 0 < w
  mul : ∀ τ ∈ aux_sym_108 𝔥, a 1 τ = τ ∧ ∀ γ, a γ τ ∈ aux_sym_108 𝔥 ∧
    ∀ δ, a (δ * γ) τ = a δ (a γ τ) ∧ j (δ * γ) τ = j δ (a γ τ) * j γ τ
  aux_sym_5811 : ∀ γ, aux_sym_8435 (aux_sym_108 𝔥) (j γ) ∧ ∀ p q, aux_sym_8435 (aux_sym_108 𝔥) fun τ => a γ τ p q
  rat : ∀ γ, ∃ (φ : 𝔥 ≃ₗ⁅ℚ⁆ 𝔥) (ψ : AuxNs196 g ℝ →ₗ[ℝ] AuxNs196 g ℝ),
    (∀ A : 𝔥, ψ (A.1.map (Rat.cast : ℚ → ℝ)) = (φ A).1.map (Rat.cast : ℚ → ℝ)) ∧
      ∀ τ ∈ aux_sym_108 𝔥, ∀ Y, auxDef_6068 τ Y → auxDef_6068 (a γ τ) (ψ Y)
  aux_sym_3790 : ∀ γ, ∀ τ ∈ aux_sym_108 𝔥, ‖j γ τ‖ ^ 2 * ((a γ τ).map im).det ^ w = (τ.map im).det ^ w
  arith : ∃ (G₀ : Subgroup G) (N : ℕ), G₀.Normal ∧ G₀.FiniteIndex ∧ 0 < N ∧ (∀ γ ∈ G₀, ∃ δ, aux_sym_96 𝔥 a j w γ δ) ∧
    ∀ δ : aux_sym_5458 g, (∀ p q, (N : ℤ) ∣ (δ.1 - 1) p q) → AuxStruct196 𝔥 (δ.1.map (Int.cast : ℤ → ℝ)) → ∃ γ ∈ G₀, aux_sym_96 𝔥 a j w γ δ

structure AuxNs2025 (Γ : Subgroup G) (k : ℕ) (f : aux_sym_3628 g → ℂ) : Prop where
  holo : aux_sym_8435 (aux_sym_108 𝔥) f
  inv : ∀ γ ∈ Γ, ∀ τ ∈ aux_sym_108 𝔥, f (a γ τ) = j γ τ ^ k * f τ
  aux_sym_6938 : ∃ (C : ℝ) (n : ℕ), ∀ τ ∈ aux_sym_108 𝔥, ∀ Y, auxDef_6068 τ Y →
    ‖f τ‖ ^ 2 * (τ.map im).det ^ (w * k) ≤ C * (1 + (Yᵀ * Y).trace) ^ n

def aux_sym_4531 (Γ : Subgroup G) : Set (aux_sym_3628 g → ℂ) := {f | ∃ k, AuxNs2025 𝔥 a j w Γ k f}

def AuxNs5216 (Γ : Subgroup G) (S : Set (aux_sym_3628 g)) : Prop := ∃ 𝔨 ≤ 𝔥, (aux_sym_108 𝔨).Nonempty ∧ S = aux_decl_279 a Γ (aux_sym_108 𝔨)

end

def AuxNs305 : Prop := ∀ (g : ℕ) (𝔥 : LieSubalgebra ℚ (AuxNs196 g ℚ)) (G : Type) [Group G] (a : G → aux_sym_3628 g → aux_sym_3628 g)
  (j : G → aux_sym_3628 g → ℂ) (w : ℕ), aux_sym_2482 𝔥 a j w → ∀ τ ∈ aux_sym_108 𝔥, ∀ Y, auxDef_6068 τ Y →
    AuxNs6434 (aux_sym_108 𝔥) (aux_sym_4531 𝔥 a j w ⊤) (AuxNs5216 𝔥 a ⊤) (fun p q => ∃ γ, q = a γ p)
      (Module.finrank ℝ ↥(submoduleDef_92 (𝔥 : Set (AuxNs196 g ℚ)) ⊓
        LinearMap.ker (LinearMap.mulLeft ℝ Y + LinearMap.mulRight ℝ Y)) / 2)

def auxDef_13675 (u : AuxNs196 g ℝ) (τ : aux_sym_3628 g) : aux_sym_3628 g := (u.map ofReal).toBlocks₂₁ * τ + (u.map ofReal).toBlocks₂₂
def aux_sym_4719 (u : AuxNs196 g ℝ) (τ : aux_sym_3628 g) : aux_sym_3628 g := ((u.map ofReal).toBlocks₁₁ * τ + (u.map ofReal).toBlocks₁₂) * (auxDef_13675 u τ)⁻¹

def detSubgroupFinsetDef : Prop := ∀ (g : ℕ) (𝔥 : LieSubalgebra ℚ (AuxNs196 g ℚ)) (Γ : Subgroup (symplecticGroup (Fin g) ℝ)),
  (∀ A ∈ 𝔥, Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A = 0) → (aux_sym_108 𝔥).Nonempty → (∀ u ∈ Γ, AuxStruct196 𝔥 u.1) →
  (∃ F : Finset Γ, ∀ u : Γ, ∃ v ∈ F, ∃ δ : aux_sym_5458 g, (u * v⁻¹).1.1 = δ.1.map (Int.cast : ℤ → ℝ)) →
  (∃ N : ℕ, 0 < N ∧ ∀ δ : aux_sym_5458 g, (∀ p q, (N : ℤ) ∣ (δ.1 - 1) p q) → AuxStruct196 𝔥 (δ.1.map (Int.cast : ℤ → ℝ)) →
    ∃ u : Γ, u.1.1 = δ.1.map (Int.cast : ℤ → ℝ)) →
  aux_sym_2482 𝔥 (fun u : Γ => aux_sym_4719 u.1.1) (fun u τ => (auxDef_13675 u.1.1 τ).det) 1

def auxDef_11364 : Prop := AuxNs305 ∧ detSubgroupFinsetDef

end AuxNs383
