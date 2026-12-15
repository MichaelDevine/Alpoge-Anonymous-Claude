module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLtPart10
public import Proofs.CoreArithmetic.CorollariesMatrixZmodMatrixPart2

@[expose] public section

namespace Corollaries

open PowerSeries

theorem coeff_lt_lem_58 : DerivStruct28 := by
  intro A _ ι s a k e u hk hu
  rw [deriv_prop_lem_52, sum_prod_mem_lem_182]
  congr 1
  ext n
  simp only [map_sum, coeff_C_mul, core_arithmetic_lt_lem_814 (hk _) (hu _), coeff_mk,
    mul_neg, Finset.sum_neg_distrib, neg_inj]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

end Corollaries
