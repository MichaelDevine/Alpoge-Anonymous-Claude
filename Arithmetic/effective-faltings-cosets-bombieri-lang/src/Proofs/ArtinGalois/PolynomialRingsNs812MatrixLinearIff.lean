module
public import Mathlib

@[expose] public section
namespace Arithmetic2.CompleteVarieties.PolynomialRingsNs812

private theorem matrix_linear_iff_lem_590 {K ι : Type} [Field K] [CharZero K] (y : ι → K) :
    AlgebraicIndependent (⊥ : IntermediateField ℚ K) y ↔ AlgebraicIndependent ℚ y :=
  algebraicIndependent_ringHom_iff_of_comp_eq (x := y)
    ((IntermediateField.botEquiv ℚ K).symm.toRingEquiv) (RingHom.id K) Function.injective_id
    (RingHom.ext_rat _ _)

theorem matrix_linear_iff_lem_1084 {K ι : Type} [Field K] [CharZero K] (x : ι → K) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ K) x ↔ IsTranscendenceBasis ℚ x := by
  simp only [IsTranscendenceBasis, AlgebraicIndepOn, matrix_linear_iff_lem_590]

end Arithmetic2.CompleteVarieties.PolynomialRingsNs812
