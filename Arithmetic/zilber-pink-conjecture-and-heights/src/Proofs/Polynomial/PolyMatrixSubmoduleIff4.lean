import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix74
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly169
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly171

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5021
open aux_sym_6671 Matrix
open aux_sym_6671.W (aux_sym_816 auxDef_194)
theorem aux_sym_1496 {σ K : Type} [Fintype σ] [Field K] {R : ℕ} {x : σ → K} : auxDef_6426 K R x ↔ aux_sym_8288 R x := ⟨fun h i => h (i, ()), fun h j => h j.1⟩
variable (F : Sc)
def auxDef_3558 : Prop := ∀ R (σ : Type) [Fintype σ] (S : Set (σ → ℂ)), aux_sym_6058 R → Fintype.card σ ≤ R → (∀ x ∈ S, aux_sym_8288 R x) →
  ∃ m ≤ F R, ∃ b : Module.Basis (Fin m) ℤ (Submodule.span ℤ S), ∀ i, aux_sym_8288 (F R) (b i).1
def auxDef_12405 : Prop := ∀ R n (U : aux_sym_5898 n), aux_sym_6058 R → n ≤ R → (aux_sym_5784 R U → aux_sym_2902.AuxNs4273 U (F R)) ∧ (aux_sym_2902.AuxNs4273 U R → aux_sym_5784 R U)
def matrixSumDef_7 : Prop := ∀ D R, aux_sym_2788 D R → ∃ m ≤ D.n, ∃ (E : Fin m → AuxStruct54) (π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ)
  (ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ), (∀ j, aux_sym_2788 (E j) (F R) ∧ auxDef_194 (E j) ∧ AuxNs4330 (F R) (π j) ∧ AuxNs4330 (F R) (ι j) ∧ D.Hom (E j) (π j) ∧
    π j * ι j = 1 ∧ ∀ i, i ≠ j → π i * ι j = 0) ∧ (∀ y ∈ D.X, ∑ j, aux_sym_816 (ι j * π j) y = y) ∧
    ∀ x, (∀ j, π j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ aux_sym_8218 x = 0
def auxDef_1136 : Prop := ∀ D 𝔱 R, aux_sym_2788 D R → aux_sym_5784 R 𝔱 → AuxNs64.One D 𝔱 → ∃ ρ : AuxNs64.aux_sym_9152 D 𝔱, (∀ i, aux_sym_8288 (F R) (ρ.e i)) ∧ aux_sym_10453 (F R) ρ.ω
def auxDef_4967 : Prop := ∀ D c 𝔱 U R, AuxNs3992 R D c 𝔱 → AuxNs6498.finrankDef_2 c 𝔱 U → ∃ D₁ h_step_7904 φ z, aux_sym_3000.AuxNs3273 c 𝔱 U D₁ h_step_7904 φ z ∧ aux_sym_2788 D₁ (F R) ∧ aux_sym_5784 (F R) h_step_7904 ∧
  aux_sym_10453 (F R) φ ∧ aux_sym_8288 (F R) z
def auxDef_13919 : Prop := ∀ (D : AuxStruct54) 𝔱 x R, aux_sym_9112 R D.L → aux_sym_5784 R 𝔱 → aux_sym_4504.AuxNs6081 D 𝔱 x → ∃ δ₀, AuxNs5964.AuxNs163 D 𝔱 δ₀ ∧ AuxNs4330 (F R) δ₀ ∧
  (∀ δ, aux_sym_4504.AuxNs742 D 𝔱 δ → ∃ P : Polynomial ℚ, δ = Polynomial.aeval δ₀ P) ∧ ∃ P : Polynomial ℂ, D.aux_sym_905 x = Polynomial.aeval (AuxNs6498.aux_decl_38 δ₀) P
end aux_sym_4729.aux_sym_5021
