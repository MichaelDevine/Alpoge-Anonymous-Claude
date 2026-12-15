module

public import Proofs.CoreArithmetic.CoreArithmeticNs1810PolyProd16

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs3950.CoreArithmeticNs3452

open Polynomial ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs3950

variable {k : ℕ} (node : Fin k → ℤ)

def prod_eq_of_matrix_sum_lem (m : ℕ) (v : Fin k) (j i : ℕ) : ℤ :=
  (taylor (node v) (X ^ i * polyProdDef_16 node ^ j)).coeff m

def poly_coeff_mem_of_mvpoly_lem (s p : ℕ) (v : Fin k) : ℤ :=
  (taylor (node v) (polyProdDef_16 node ^ s)).coeff p

theorem core_arithmetic_eq_lem_5784 (v : Fin k) : polyProdDef_16 node = (X - C (node v)) * polyMatrixProdDef node v := by
  unfold polyProdDef_16 polyMatrixProdDef
  exact (Finset.mul_prod_erase Finset.univ (fun w => X - C (node w)) (Finset.mem_univ v)).symm

theorem core_arithmetic_eq_lem_12376 (v : Fin k) (s : ℕ) :
    taylor (node v) (polyProdDef_16 node ^ s) = X ^ s * taylor (node v) (polyMatrixProdDef node v) ^ s := by
  rw [taylor_pow, core_arithmetic_eq_lem_5784 node v, taylor_mul, map_sub, taylor_X, taylor_C, add_sub_cancel_right,
    mul_pow]

theorem coeff_eq_zero_lem_324 {m j : ℕ} (v : Fin k) (i : ℕ) (h : m < j) : prod_eq_of_matrix_sum_lem node m v j i = 0 := by
  unfold prod_eq_of_matrix_sum_lem
  rw [taylor_mul, core_arithmetic_eq_lem_12376, mul_left_comm, coeff_X_pow_mul', if_neg (by omega)]

theorem coeff_prod_eq_zero_lem {s p : ℕ} (v : Fin k) (h : p < s) : poly_coeff_mem_of_mvpoly_lem node s p v = 0 := by
  unfold poly_coeff_mem_of_mvpoly_lem
  rw [core_arithmetic_eq_lem_12376, coeff_X_pow_mul', if_neg (by omega)]

theorem prod_mem_lem_312 (v : Fin k) (s : ℕ) :
    poly_coeff_mem_of_mvpoly_lem node s s v = (∏ w ∈ Finset.univ.erase v, (node v - node w)) ^ s := by
  unfold poly_coeff_mem_of_mvpoly_lem
  rw [core_arithmetic_eq_lem_12376, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, ← taylor_pow,
    taylor_coeff_zero, eval_pow]
  congr 1
  simp [polyMatrixProdDef, eval_prod]

theorem core_arithmetic_ne_zero_of_inj_lem_6 (hinj : Function.Injective node) (v : Fin k) (s : ℕ) :
    poly_coeff_mem_of_mvpoly_lem node s s v ≠ 0 := by
  rw [prod_mem_lem_312]
  refine pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun w hw => sub_ne_zero.mpr fun h => ?_)
  exact (Finset.ne_of_mem_erase hw) (hinj h).symm

theorem sum_mem_lem_1614 (v : Fin k) (m j i s : ℕ) :
    prod_eq_of_matrix_sum_lem node m v (j + s) i =
      ∑ p ∈ Finset.range (m + 1), poly_coeff_mem_of_mvpoly_lem node s p v * prod_eq_of_matrix_sum_lem node (m - p) v j i := by
  unfold prod_eq_of_matrix_sum_lem poly_coeff_mem_of_mvpoly_lem
  rw [show (X ^ i * polyProdDef_16 node ^ (j + s) : ℤ[X]) = polyProdDef_16 node ^ s * (X ^ i * polyProdDef_16 node ^ j) by ring,
    taylor_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem sum_mem_lem_370 (v : Fin k) (m j i s : ℕ) :
    prod_eq_of_matrix_sum_lem node (m + s) v (j + s) i =
      ∑ q ∈ Finset.range (m + 1), poly_coeff_mem_of_mvpoly_lem node s (s + q) v * prod_eq_of_matrix_sum_lem node (m - q) v j i := by
  rw [sum_mem_lem_1614, show m + s + 1 = s + (m + 1) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero (fun p hp => by rw [coeff_prod_eq_zero_lem node v (Finset.mem_range.mp hp), zero_mul]),
    zero_add]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [show m + s - (s + q) = m - q by omega]

end ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs3950.CoreArithmeticNs3452
