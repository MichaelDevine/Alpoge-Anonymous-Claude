import Mathlib
import Proofs.General.AlgHomProd
import Proofs.General.AlgHomEq3

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

namespace aux_sym_141

open scoped TensorProduct

variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]

theorem alg_hom_norm_eq_of_galois_lem [FiniteDimensional K M] [IsGalois K M] (y : M) :
    aux_sym_2804 K M F (1 ⊗ₜ[K] y) = algebraMap F (F ⊗[K] M) (algebraMap K F (Algebra.norm K y)) := by
  classical
  have h1 : ∀ τ : M ≃ₐ[K] M, aux_sym_47 K M F τ (1 ⊗ₜ[K] y) =
      Algebra.TensorProduct.includeRight (R := K) (A := F) (τ y) := by
    intro τ
    simp [aux_sym_47, Algebra.TensorProduct.includeRight_apply]
  unfold aux_sym_2804
  rw [Finset.prod_congr rfl (fun τ _ => h1 τ), ← map_prod,
    ← Algebra.norm_eq_prod_automorphisms, AlgHom.commutes,
    IsScalarTower.algebraMap_apply K F (F ⊗[K] M)]

end aux_sym_141

end AuxNs5869

end AuxNs3766

end AuxNs288
