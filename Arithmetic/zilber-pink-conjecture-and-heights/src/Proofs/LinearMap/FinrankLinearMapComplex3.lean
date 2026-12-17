import Proofs.Matrix.MatrixTraceSubmodule26

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199

def linearMapComplexDef_47 : Prop := ∀ (𝔲 : Type) [LieRing 𝔲] [LieAlgebra ℂ 𝔲] [FiniteDimensional ℂ 𝔲] [LieAlgebra.IsKilling ℂ 𝔲]
  (𝔥 : LieSubalgebra ℂ 𝔲) 𝓜, AuxNs534 𝔥 𝓜 → LieAlgebra.IsKilling ℂ 𝔥 ∧ (∀ t : 𝔲 →ₗ⁅ℂ⁆ 𝔲, (∀ x ∈ 𝔥, t x = x) → ∀ x, t x = x) ∧
    ∀ (𝔳 : Type) [LieRing 𝔳] [LieAlgebra ℂ 𝔳] (π : 𝔲 →ₗ⁅ℂ⁆ 𝔳), Function.Surjective π → AuxNs534 (𝔥.map π) (π '' 𝓜)
def finrankComplexDef_8 : Prop := Lie.auxDef_2306 fun {𝔤 _ _ H _} _ => ∀ (𝔲 : LieSubalgebra ℂ 𝔤) (𝔥 : LieSubalgebra ℂ 𝔲) 𝓜,
  LieAlgebra.IsKilling ℂ 𝔲 → AuxNs534 𝔥 𝓜 → Lie.aux_sym_22 H 𝔲 → Lie.aux_sym_22 H (𝔥.map 𝔲.incl) →
  (∀ μ ∈ 𝓜, μ.1 ∈ H ∧ LieAlgebra.ad ℂ 𝔤 μ.1 ^ 3 = LieAlgebra.ad ℂ 𝔤 μ.1) →
  (∀ I : LieIdeal ℂ 𝔲, (∀ x ∈ I, x ∈ 𝔥) → I = ⊥) →
  (∀ z ∈ H, z ≠ 0 → (∀ x ∈ 𝔲, ⁅x, z⁆ = 0) → ∀ a : 𝔤, ⁅z, a⁆ = 0 → (∀ x ∈ 𝔥, ⁅x.1, a⁆ = 0) → ∀ x ∈ 𝔲, ⁅x, a⁆ = 0) →
  4 ≤ Module.finrank ℂ (LieModule.maxTrivSubmodule ℂ 𝔲 𝔤) ∨ ∀ a : 𝔤, (∀ x ∈ 𝔥, ⁅x.1, a⁆ = 0) → ∀ x ∈ 𝔲, ⁅x, a⁆ = 0
def auxDef_11974 : Prop := auxDef_375 → linearMapComplexDef_47 → Lie.matrixDef_135 → Lie.matrixDef_312 → Lie.auxDef_229 → finrankComplexDef_8
def auxDef_1300 : Prop := complexDef_83 → finrankComplexDef_8 → auxDef_10044

end aux_sym_6671.aux_sym_3199
