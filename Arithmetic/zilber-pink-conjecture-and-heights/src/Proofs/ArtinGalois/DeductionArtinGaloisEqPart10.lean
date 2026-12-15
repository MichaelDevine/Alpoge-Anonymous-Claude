import Mathlib
import Proofs.CoreArithmetic.DeductionArithmeticAction
import Proofs.CoreArithmetic.DeductionMatrixSumEq

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

namespace Local2

open scoped TensorProduct

variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]

theorem artin_galois_eq_of_galois_lem_30 [FiniteDimensional K M] [IsGalois K M] (y : M) :
    norm_integral_eq_of_measurable_lem K M F (1 ⊗ₜ[K] y) = algebraMap F (F ⊗[K] M) (algebraMap K F (Algebra.norm K y)) := by
  classical
  have h1 : ∀ τ : M ≃ₐ[K] M, arithmeticAction K M F τ (1 ⊗ₜ[K] y) =
      Algebra.TensorProduct.includeRight (R := K) (A := F) (τ y) := by
    intro τ
    simp [arithmeticAction, Algebra.TensorProduct.includeRight_apply]
  unfold norm_integral_eq_of_measurable_lem
  rw [Finset.prod_congr rfl (fun τ _ => h1 τ), ← map_prod,
    ← Algebra.norm_eq_prod_automorphisms, AlgHom.commutes,
    IsScalarTower.algebraMap_apply K F (F ⊗[K] M)]

end Local2

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
