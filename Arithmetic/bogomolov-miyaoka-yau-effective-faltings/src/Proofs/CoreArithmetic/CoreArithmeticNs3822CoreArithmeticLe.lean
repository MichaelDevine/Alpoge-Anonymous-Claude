import Mathlib

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50.ConvexMeasureNs1032.MatrixLinearNs602.CoreArithmeticNs3822

variable {L A : Type} [Field L] [CommRing A] [Algebra L A]

theorem core_arithmetic_le_of_ideal_lem_2 [IsAlgClosed L] [Algebra.FiniteType L A] (J : Ideal A) (matrix_eq_zero_lem_168 : J ≠ ⊤) :
    ∃ χ : A →ₐ[L] L, J ≤ RingHom.ker χ := by
  obtain ⟨M, hM, h_step_hyp_7114⟩ := Ideal.exists_le_maximal J matrix_eq_zero_lem_168
  let _ : Field (A ⧸ M) := Ideal.Quotient.field M
  have _ : Algebra.FiniteType L (A ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ L M) (Ideal.Quotient.mkₐ_surjective L M)
  have _ : Module.Finite L (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing L (A ⧸ M)
  refine ⟨(IsAlgClosed.lift : A ⧸ M →ₐ[L] L).comp (Ideal.Quotient.mkₐ L M), fun x hx => ?_⟩
  have : Ideal.Quotient.mk M x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (h_step_hyp_7114 hx)
  simp [RingHom.mem_ker, this]

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50.ConvexMeasureNs1032.MatrixLinearNs602.CoreArithmeticNs3822
