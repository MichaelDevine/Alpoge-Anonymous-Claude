module
public import Proofs.AbelianHeights.MatrixLinearNs1212AbelianHeightsStruct122

namespace Arithmetic2.AbelianHeights.Neron.MatrixLinearNs1212
open MvPolynomial

private theorem matrix_linear_eq_of_lin_indep_lem_28 {L K ι : Type} [Field L] [Field K] [Algebra L K] (T : ι → K) :
    AlgebraicIndependent L T ↔ LinearIndependent L fun d : ι →₀ ℕ => d.prod fun i n => T i ^ n := by
  have e : (fun d : ι →₀ ℕ => d.prod fun i n => T i ^ n) = (aeval T).toLinearMap ∘ basisMonomials ι L :=
    funext fun d => by simp [aeval_monomial]
  rw [e]
  exact ⟨fun h => (basisMonomials ι L).linearIndependent.map' _ (LinearMap.ker_eq_bot.2 h),
    fun h => LinearMap.injective_of_linearIndependent (basisMonomials ι L).span_eq h⟩

public theorem matrix_linear_eq_lem_5790 : IsAbelianHeightsEqPred886 := by
  intro L K L' K' _ _ _ _ _ _ _ _ ι T h hT
  have h₂ := h.2.1
  rw [toAlgebra_algebraMap, toAlgebra_algebraMap] at h₂
  rw [matrix_linear_eq_of_lin_indep_lem_28] at hT ⊢
  refine linearIndependent_iff_finset_linearIndependent.2 fun s => ?_
  rw [← linearIndependent_equiv s.equivFin.symm]
  convert h₂ _ _ (hT.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective)) using 1
  exact funext fun i => by simp [Finsupp.prod]

end Arithmetic2.AbelianHeights.Neron.MatrixLinearNs1212
