import Mathlib

noncomputable section

open NumberField
open scoped TensorProduct

namespace Arithmetic2.MilnorWood.WittSubspaceWeightsNs4.CoreArithmeticNs1800

theorem artin_galois_prop_lem_2378 (F E E' : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [Field E'] [NumberField E'] [Algebra F E'] : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L)
      (_ : Algebra E L) (_ : Algebra E' L), IsScalarTower F E L ∧ IsScalarTower F E' L := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (E ⊗[F] E')
  let _ : Field (E ⊗[F] E' ⧸ M) := Ideal.Quotient.field M
  let matrix_linear_eq_lem_9748 : Algebra E' (E ⊗[F] E' ⧸ M) :=
    ((Ideal.Quotient.mk M).comp (Algebra.TensorProduct.includeRight : E' →ₐ[F] E ⊗[F] E').toRingHom).toAlgebra
  have h_step_hyp_47274 : IsScalarTower F E' (E ⊗[F] E' ⧸ M) := IsScalarTower.of_algebraMap_eq fun x => by
    show Ideal.Quotient.mk M (algebraMap F (E ⊗[F] E') x) =
      Ideal.Quotient.mk M (Algebra.TensorProduct.includeRight (algebraMap F E' x))
    rw [AlgHom.commutes]
  have : CharZero (E ⊗[F] E' ⧸ M) := charZero_of_injective_algebraMap (algebraMap F (E ⊗[F] E' ⧸ M)).injective
  have : Module.Finite F (E ⊗[F] E' ⧸ M) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ F M).toLinearMap (Ideal.Quotient.mkₐ_surjective F M)
  have hfin : Module.Finite ℚ (E ⊗[F] E' ⧸ M) := Module.Finite.trans F _
  have sum_exists_of_lin_indep_lem : NumberField (E ⊗[F] E' ⧸ M) := @NumberField.mk _ _ ‹_› (by convert hfin; exact Subsingleton.elim _ _)
  exact ⟨E ⊗[F] E' ⧸ M, inferInstance, sum_exists_of_lin_indep_lem, inferInstance, inferInstance, matrix_linear_eq_lem_9748, inferInstance, h_step_hyp_47274⟩

end Arithmetic2.MilnorWood.WittSubspaceWeightsNs4.CoreArithmeticNs1800
