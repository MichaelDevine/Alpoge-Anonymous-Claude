import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.CoreArithmeticNs640Ideal82

namespace Deduction.WittSubspaceNs668.CoreArithmeticNs640

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem ideal_eq_lem_174 :
    ∃ m : ℕ, 0 < m ∧ ∀ p : Ideal (𝓞 K), p ≠ ⊥ → ∃ x : 𝓞 K, Ideal.span {x} = p ^ m := by
  classical
  refine ⟨Fintype.card (ClassGroup (𝓞 K)), Fintype.card_pos, fun p hp => ?_⟩
  have hp0 : p ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero hp
  have matrix_linear_eq_lem_7668 : p ^ Fintype.card (ClassGroup (𝓞 K)) ∈ nonZeroDivisors (Ideal (𝓞 K)) := pow_mem hp0 _
  have h1 : ClassGroup.mk0 ⟨p ^ Fintype.card (ClassGroup (𝓞 K)), matrix_linear_eq_lem_7668⟩ = 1 := by
    have e : (⟨p ^ Fintype.card (ClassGroup (𝓞 K)), matrix_linear_eq_lem_7668⟩ : nonZeroDivisors (Ideal (𝓞 K))) =
        (⟨p, hp0⟩ : nonZeroDivisors (Ideal (𝓞 K))) ^ Fintype.card (ClassGroup (𝓞 K)) := rfl
    rw [e, map_pow]
    exact pow_card_eq_one
  have h_eq_hyp_2918 := (ClassGroup.mk0_eq_one_iff matrix_linear_eq_lem_7668).mp h1
  exact ⟨Submodule.IsPrincipal.generator _, Ideal.span_singleton_generator _⟩

end

end Deduction.WittSubspaceNs668.CoreArithmeticNs640
