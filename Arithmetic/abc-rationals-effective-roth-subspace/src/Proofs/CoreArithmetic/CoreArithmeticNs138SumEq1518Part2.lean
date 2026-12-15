import Proofs.WittSubspace.CoreArithmeticNs138Matrix532Part2

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs138
open Polynomial

namespace CoreArithmeticNs2298

theorem sum_eq_lem_1518 {d : ℕ} (c : ℚ) (u u' : Fin d → ℚ) :
    (∑ i, C ((c • u + u') i) * X ^ (i : ℕ)) =
      c • (∑ i, C (u i) * X ^ (i : ℕ)) + ∑ i, C (u' i) * X ^ (i : ℕ) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, C_add, C_mul, add_mul,
    Finset.sum_add_distrib, Finset.smul_sum, smul_eq_C_mul, mul_assoc]

end CoreArithmeticNs2298

theorem core_arithmetic_eq_lem_23000 : CoreArithmeticNs2298 := by
  intro F _ _ d x₀ c u u'
  simp only [PolynomialRingsNs1930.AbelianHeightsNs338.MatrixLinearNs108]
  rw [CoreArithmeticNs2298.sum_eq_lem_1518, map_add, map_smul, map_add, map_smul, Algebra.smul_def, eq_ratCast]
  ring

end ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs138
