import Proofs.PolynomialRings.PolynomialRingsNs1992PolynomialRingsNs1378

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992

theorem polynomial_rings_eq_lem_472 : MvpolyPolySuppStruct2 := by
  intro σ K _ S F R hR hRS h_step_hyp_46990
  obtain ⟨G, rfl⟩ := h_step_hyp_46990
  have hF : F ≠ 0 := left_ne_zero_of_mul hR
  have hG : G ≠ 0 := right_ne_zero_of_mul hR
  rw [MvPolynomial.mem_supported] at hRS ⊢
  intro i hi
  apply hRS
  rw [Finset.mem_coe, mem_vars_iff_degreeOf_ne_zero] at hi ⊢
  rw [degreeOf_mul_eq hF hG]
  omega

end Arithmetic2.PolynomialRingsNs1992
