import Mathlib

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204.AuxNs3344.AuxNs1551.IdealRingHomNs4

variable {L A : Type} [Field L] [CommRing A] [Algebra L A]

theorem ring_hom_alg_hom_le_of_ideal_lem [IsAlgClosed L] [Algebra.FiniteType L A] (J : Ideal A) (aux_sym_5952 : J ≠ ⊤) :
    ∃ χ : A →ₐ[L] L, J ≤ RingHom.ker χ := by
  obtain ⟨M, hM, h_step_6228⟩ := Ideal.exists_le_maximal J aux_sym_5952
  let _ : Field (A ⧸ M) := Ideal.Quotient.field M
  have _ : Algebra.FiniteType L (A ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ L M) (Ideal.Quotient.mkₐ_surjective L M)
  have _ : Module.Finite L (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing L (A ⧸ M)
  refine ⟨(IsAlgClosed.lift : A ⧸ M →ₐ[L] L).comp (Ideal.Quotient.mkₐ L M), fun x hx => ?_⟩
  have : Ideal.Quotient.mk M x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (h_step_6228 hx)
  simp [RingHom.mem_ker, this]

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204.AuxNs3344.AuxNs1551.IdealRingHomNs4
