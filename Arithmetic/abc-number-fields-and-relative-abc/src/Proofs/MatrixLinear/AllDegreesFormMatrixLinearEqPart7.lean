import Proofs.MatrixLinear.AllDegreesFormNormSumEqPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem matrix_linear_eq_of_lin_indep_submodule_lem_14 {M E : Type} [AddCommGroup M] [AddCommGroup E]
    [Module ℝ E] {n : ℕ}
    (ψ : M →+ E) (hψ : Function.Injective ψ) (v : Basis (Fin n) ℤ M)
    (core_arithmetic_eq_lem_15176 : LinearIndependent ℝ (ψ ∘ v))
    (b' : Fin n → E) (h_mem_hyp_2074 : Submodule.span ℤ (Set.range b') =
        Submodule.span ℤ (Set.range (ψ ∘ v))) :
    ∃ e : Basis (Fin n) ℤ M, ∀ j, ψ (e j) = b' j := by
  have hR : Submodule.span ℝ (Set.range b') = Submodule.span ℝ (Set.range (ψ ∘ v)) := by
    rw [← Submodule.span_span_of_tower ℤ ℝ (Set.range b'), h_mem_hyp_2074, Submodule.span_span_of_tower]
  have hb : LinearIndependent ℝ b' := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hR, ← Set.finrank]
    exact (linearIndependent_iff_card_eq_finrank_span.1 core_arithmetic_eq_lem_15176)
  have hU : IsMatrixEqZeroPred (1 : Matrix (Fin n) (Fin n) ℤ) :=
    ⟨fun i => Matrix.one_apply_eq i, fun i j hij => Matrix.one_apply_ne hij.ne⟩
  obtain ⟨e, he⟩ := sum_eq_of_lin_indep_submodule_lem_6 ψ hψ v b' hb h_mem_hyp_2074 1 hU
  refine ⟨e, fun j => ?_⟩
  rw [he j]
  simp [Matrix.one_apply]

end Arithmetic2.AllDegreesForm
