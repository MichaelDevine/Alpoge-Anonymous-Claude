module
public import Proofs.WittSubspace.CoreArithmeticNs156WittSubspaceNs630

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem polynomial_rings_ne_zero_lem_516 : IsPrimeEqPred82 := by
  intro p _ m a
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [deg_ne_lem, val_iff_lem_160, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [WittJetPolynomials.sumDef_514, smul_eq_mul, nsmul_eq_mul, Pi.one_apply, Nat.cast_mul, Nat.cast_pow, pow_succ]
  field_simp

end Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
