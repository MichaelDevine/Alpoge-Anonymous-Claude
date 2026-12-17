module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation24

@[expose] public section

namespace AuxNs3019.AuxNs1621

open MvPolynomial

private lemma intermediate_field_mem_of_mvpoly_alg_hom_lem {m : ℕ} {K : Type} [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K) (p : MvPolynomial (Fin m) ℚ) :
    ψ p ∈ IntermediateField.adjoin ℚ (Set.range fun j => ψ (X j)) := by
  apply IntermediateField.algebra_adjoin_le_adjoin
  have hp : p ∈ Algebra.adjoin ℚ (Set.range (X : Fin m → MvPolynomial (Fin m) ℚ)) := by
    rw [adjoin_range_X]
    trivial
  rw [show (Set.range fun j => ψ (X j)) = ψ '' Set.range X from Set.range_comp ψ X,
    Algebra.adjoin_image]
  exact ⟨p, hp, rfl⟩

theorem aux_lem_12670 : intermediateFieldMvpolyIdealDef_4 := by
  intro m P K _ _ ψ hψ
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨a, b, -, rfl⟩ := hψ.2 z
  exact div_mem (intermediate_field_mem_of_mvpoly_alg_hom_lem ψ a) (intermediate_field_mem_of_mvpoly_alg_hom_lem ψ b)

end AuxNs3019.AuxNs1621
