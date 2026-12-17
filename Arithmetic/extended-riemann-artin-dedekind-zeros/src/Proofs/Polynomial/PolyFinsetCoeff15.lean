module

public import Proofs.Polynomial.PolyMatrixFinset11

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs6776.PolyFinsetNs5

open Polynomial aux_sym_10207.aux_sym_4778.AuxNs6776

variable {k : ℕ} (node : Fin k → ℤ)

def aux_sym_6077 (m : ℕ) (v : Fin k) (j i : ℕ) : ℤ :=
  (taylor (node v) (X ^ i * polyProdDef_9 node ^ j)).coeff m

def aux_decl_444 (s p : ℕ) (v : Fin k) : ℤ :=
  (taylor (node v) (polyProdDef_9 node ^ s)).coeff p

theorem aux_eq_lem_3816 (v : Fin k) : polyProdDef_9 node = (X - C (node v)) * auxDef_5833 node v := by
  unfold polyProdDef_9 auxDef_5833
  exact (Finset.mul_prod_erase Finset.univ (fun w => X - C (node w)) (Finset.mem_univ v)).symm

theorem aux_eq_lem_7989 (v : Fin k) (s : ℕ) :
    taylor (node v) (polyProdDef_9 node ^ s) = X ^ s * taylor (node v) (auxDef_5833 node v) ^ s := by
  rw [taylor_pow, aux_eq_lem_3816 node v, taylor_mul, map_sub, taylor_X, taylor_C, add_sub_cancel_right,
    mul_pow]

theorem aux_eq_zero_lem_1998 {m j : ℕ} (v : Fin k) (i : ℕ) (h : m < j) : aux_sym_6077 node m v j i = 0 := by
  unfold aux_sym_6077
  rw [taylor_mul, aux_eq_lem_7989, mul_left_comm, coeff_X_pow_mul', if_neg (by omega)]

theorem aux_eq_zero_lem_2097 {s p : ℕ} (v : Fin k) (h : p < s) : aux_decl_444 node s p v = 0 := by
  unfold aux_decl_444
  rw [aux_eq_lem_7989, coeff_X_pow_mul', if_neg (by omega)]

theorem finset_prod_eq_lem_19 (v : Fin k) (s : ℕ) :
    aux_decl_444 node s s v = (∏ w ∈ Finset.univ.erase v, (node v - node w)) ^ s := by
  unfold aux_decl_444
  rw [aux_eq_lem_7989, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, ← taylor_pow,
    taylor_coeff_zero, eval_pow]
  congr 1
  simp [auxDef_5833, eval_prod]

theorem aux_ne_zero_lem_826 (hinj : Function.Injective node) (v : Fin k) (s : ℕ) :
    aux_decl_444 node s s v ≠ 0 := by
  rw [finset_prod_eq_lem_19]
  refine pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun w hw => sub_ne_zero.mpr fun h => ?_)
  exact (Finset.ne_of_mem_erase hw) (hinj h).symm

theorem finset_sum_mem_lem_67 (v : Fin k) (m j i s : ℕ) :
    aux_sym_6077 node m v (j + s) i =
      ∑ p ∈ Finset.range (m + 1), aux_decl_444 node s p v * aux_sym_6077 node (m - p) v j i := by
  unfold aux_sym_6077 aux_decl_444
  rw [show (X ^ i * polyProdDef_9 node ^ (j + s) : ℤ[X]) = polyProdDef_9 node ^ s * (X ^ i * polyProdDef_9 node ^ j) by ring,
    taylor_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem finset_sum_mem_lem_17 (v : Fin k) (m j i s : ℕ) :
    aux_sym_6077 node (m + s) v (j + s) i =
      ∑ q ∈ Finset.range (m + 1), aux_decl_444 node s (s + q) v * aux_sym_6077 node (m - q) v j i := by
  rw [finset_sum_mem_lem_67, show m + s + 1 = s + (m + 1) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero (fun p hp => by rw [aux_eq_zero_lem_2097 node v (Finset.mem_range.mp hp), zero_mul]),
    zero_add]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [show m + s - (s + q) = m - q by omega]

end aux_sym_10207.aux_sym_4778.AuxNs6776.PolyFinsetNs5
