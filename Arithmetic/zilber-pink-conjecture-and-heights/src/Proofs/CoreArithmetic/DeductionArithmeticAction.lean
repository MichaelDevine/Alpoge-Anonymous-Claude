import Mathlib

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

namespace Local2

open scoped TensorProduct

variable (K M F : Type*) [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]

noncomputable def arithmeticAction (τ : M ≃ₐ[K] M) : F ⊗[K] M →ₐ[F] F ⊗[K] M :=
  Algebra.TensorProduct.map (AlgHom.id F F) τ.toAlgHom

noncomputable def coreArithmeticDef_2570 (τ : M ≃ₐ[K] M) : (F ⊗[K] M)ˣ →* (F ⊗[K] M)ˣ :=
  Units.map (arithmeticAction K M F τ).toMonoidHom

noncomputable def norm_integral_eq_of_measurable_lem [FiniteDimensional K M] (x : F ⊗[K] M) : F ⊗[K] M :=
  ∏ τ : M ≃ₐ[K] M, arithmeticAction K M F τ x

end Local2

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
