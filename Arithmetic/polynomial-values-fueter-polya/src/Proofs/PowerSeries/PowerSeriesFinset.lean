module
public import Proofs.PowerSeries.PowerSeriesCoeffLt
public import Proofs.PowerSeries.PowerSeriesMatrixDet6

@[expose] public section

namespace AuxNs3019

open PowerSeries

theorem aux_lem_26238 : powerSeriesFinsetSumDef := by
  intro A _ ι s a k e u hk hu
  rw [power_series_eq_lem_25, sum_prod_eq_of_power_series_lem]
  congr 1
  ext n
  simp only [map_sum, coeff_C_mul, lt_of_power_series_lem (hk _) (hu _), coeff_mk,
    mul_neg, Finset.sum_neg_distrib, neg_inj]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

end AuxNs3019
