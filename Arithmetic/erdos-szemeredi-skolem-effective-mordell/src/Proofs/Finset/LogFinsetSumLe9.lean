module
public import Proofs.MvPolynomial.MvpolyPrimeLog6

@[expose] public section

namespace aux_sym_5167.AuxNs191

theorem le_of_finset_lem_112 (r : ℕ) (S : Finset ℕ) (m : ℤ) :
    logSumDef_13 r m ≤ logFinsetSumDef_22 S m + (r : ℝ) * aux_decl_1018 S := by
  unfold logSumDef_13 logFinsetSumDef_22 aux_decl_1018
  rw [← Finset.sum_filter_add_sum_filter_not m.natAbs.primeFactors (· ∈ S), Finset.sdiff_eq_filter,
    Finset.mul_sum, add_comm (∑ l ∈ m.natAbs.primeFactors.filter (· ∉ S), _)]
  gcongr ?_ + ?_
  · calc ∑ l ∈ m.natAbs.primeFactors.filter (· ∈ S),
          ((min r (m.natAbs.factorization l) : ℕ) : ℝ) * Real.log l
        ≤ ∑ l ∈ m.natAbs.primeFactors.filter (· ∈ S), (r : ℝ) * Real.log l :=
          Finset.sum_le_sum fun l _ =>
            mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left _ _) (Real.log_natCast_nonneg l)
      _ ≤ ∑ l ∈ S, (r : ℝ) * Real.log l :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => (Finset.mem_filter.1 hl).2)
            fun l _ _ => mul_nonneg (Nat.cast_nonneg r) (Real.log_natCast_nonneg l)
  · exact Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right _ _) (Real.log_natCast_nonneg l)

theorem aux_lem_25553 : auxDef_13812 := by
  intro adm C hC n d t hn hd κ hκ F hF S _ x y hxy hm hH
  exact (hC n d t hn hd κ hκ F hF x y hxy hm hH).trans_le (le_of_finset_lem_112 _ _ _)

end aux_sym_5167.AuxNs191
