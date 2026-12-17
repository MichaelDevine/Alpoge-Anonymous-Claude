import Proofs.Convex.ConvexIntermediateFieldMatrix

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_3199
def finrankComplexDef_6 : Prop := Lie.auxDef_2306 fun {𝔤 _ _ H _} b => ∀ 𝔲 : LieSubalgebra ℂ 𝔤, Lie.Is b.A CartanMatrix.E₆ ∨ Lie.Is b.A CartanMatrix.E₇ →
  Lie.aux_sym_22 H 𝔲 → LieAlgebra.IsSimple ℂ 𝔲 → (∃ μ ∈ Lie.aux_decl_114 b 𝔲, μ ≠ 0) → ¬ H ≤ 𝔲.normalizer →
    4 ≤ Module.finrank ℂ (LieModule.maxTrivSubmodule ℂ 𝔲 𝔤)
end aux_sym_6671.aux_sym_3199
