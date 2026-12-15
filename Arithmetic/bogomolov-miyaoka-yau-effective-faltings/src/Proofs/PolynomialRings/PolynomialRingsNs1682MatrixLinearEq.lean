import Proofs.CoreArithmetic.PolynomialRingsNs1682MatrixLinearEq

noncomputable section

namespace Arithmetic2.PolynomialRingsNs1682

open Arithmetic2.ArtinGaloisNs2112

namespace PolynomialRingsNs1088

theorem matrix_linear_eq_lem_5798 {L : Type} [Field L] {ι : Type} [Fintype ι] (G : MvPolynomial ι L) (e : ℕ)
    (hG : G.IsHomogeneous e) (c : L) (y : ι → L) :
    MvPolynomial.aeval (c • y) G = c ^ e * MvPolynomial.aeval y G := by
  change MvPolynomial.eval (c • y) G = c ^ e * MvPolynomial.eval y G
  simp only [MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw := hG (MvPolynomial.mem_support_iff.mp hd)
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = e := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

end PolynomialRingsNs1088

theorem PolynomialRingsNs1088 : CoreArithmeticNs3364 := by
  intro L K _ _ _ X y c hc
  refine ⟨fun ⟨hy, h⟩ => ⟨smul_ne_zero hc hy, fun G e hG hX => ?_⟩,
    fun r v ⟨G, H, e, hG, hH, h_matrix_mem_hyp_2, hr, core_arithmetic_eq_lem_15176⟩ => ?_⟩
  · rw [PolynomialRingsNs1088.matrix_linear_eq_lem_5798 G e hG, h G e hG hX, mul_zero]
  · refine ⟨G, H, e, hG, hH, ?_, hr, ?_⟩
    · rw [PolynomialRingsNs1088.matrix_linear_eq_lem_5798 H e hH]
      exact mul_ne_zero (pow_ne_zero _ hc) h_matrix_mem_hyp_2
    · rw [PolynomialRingsNs1088.matrix_linear_eq_lem_5798 G e hG, PolynomialRingsNs1088.matrix_linear_eq_lem_5798 H e hH, core_arithmetic_eq_lem_15176,
        mul_div_mul_left _ _ (pow_ne_zero _ hc)]

end Arithmetic2.PolynomialRingsNs1682
