import Mathlib

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

namespace aux_sym_141

open scoped TensorProduct

variable (K M F : Type*) [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]

noncomputable def aux_sym_47 (τ : M ≃ₐ[K] M) : F ⊗[K] M →ₐ[F] F ⊗[K] M :=
  Algebra.TensorProduct.map (AlgHom.id F F) τ.toAlgHom

noncomputable def algHomDef_245 (τ : M ≃ₐ[K] M) : (F ⊗[K] M)ˣ →* (F ⊗[K] M)ˣ :=
  Units.map (aux_sym_47 K M F τ).toMonoidHom

noncomputable def aux_sym_2804 [FiniteDimensional K M] (x : F ⊗[K] M) : F ⊗[K] M :=
  ∏ τ : M ≃ₐ[K] M, aux_sym_47 K M F τ x

end aux_sym_141

end AuxNs5869

end AuxNs3766

end AuxNs288
