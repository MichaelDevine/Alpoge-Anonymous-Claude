module
public import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyPrime

@[expose] public section

namespace Arithmetic2.Roth.WittSubspaceNs1056

private theorem weighted_homog_prop_of_mvpoly_poly_lem_86 {σ R : Type} [CommSemiring R] {w : σ → ℕ}
    {φ : MvPolynomial σ R} {m : ℕ} (h : φ.IsWeightedHomogeneous w m) (n : ℕ) :
    (φ ^ n).IsWeightedHomogeneous w (n * m) := by
  induction n with
  | zero => simpa using MvPolynomial.isWeightedHomogeneous_one (σ := σ) (R := R) w
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul h

private theorem witt_subspace_eq_lem_3092 (E T w P j k : ℕ) (hjk : j ≤ k) (h_mem_hyp_2636 : k ≤ T) (hE : P * k ≤ E) :
    E + T * w - j * (w + P) = E - P * k + (T - k) * w + (k - j) * (w + P) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = j + d := ⟨k - j, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, T = j + d + e := ⟨T - (j + d), by omega⟩
  obtain ⟨f, rfl⟩ : ∃ f, E = P * (j + d) + f := ⟨E - P * (j + d), (Nat.add_sub_cancel' hE).symm⟩
  simp only [Nat.add_sub_cancel_left]
  apply Nat.sub_eq_of_eq_add
  ring

theorem poly_coeff_sum_exists_lem : IsPolyWeightedHomogPrimeExistsPred2 := by
  intro p _ a b E T abs_lt_lem_228 u v Q hQ
  obtain ⟨MatrixLinearNs972, h_step_hyp_45786⟩ : ∃ MatrixLinearNs972 : ArtinGaloisNs444 p, MatrixLinearNs972 = ∑ k ∈ Finset.range (T + 1),
      Polynomial.C (Q.coeff k * u ^ (T - k)) * (Polynomial.X + Polynomial.C (-v)) ^ k := ⟨_, rfl⟩
  have IsPolyCoeffNatDegLePred6 : MatrixLinearNs972.natDegree < T + 1 := by
    rw [h_step_hyp_45786]
    refine Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_)
    have hk' : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans ?_)
    rw [Polynomial.natDegree_X_add_C, mul_one]
    exact hk'
  refine ⟨MatrixLinearNs972.coeff, ?_, ?_⟩
  · have hcomp : Polynomial.eval₂ Polynomial.C (Polynomial.C u * Polynomial.X + Polynomial.C v) MatrixLinearNs972 =
        ∑ j ∈ Finset.range (T + 1), Polynomial.C (MatrixLinearNs972.coeff j) *
          (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j :=
      Polynomial.eval₂_eq_sum_range' _ IsPolyCoeffNatDegLePred6 _
    rw [← hcomp, h_step_hyp_45786]
    simp only [Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
      Polynomial.eval₂_add, Polynomial.eval₂_X]
    conv_lhs => rw [Q.as_sum_range' (T + 1) (Nat.lt_succ_of_le hQ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_neg, add_neg_cancel_right, mul_pow,
      ← pow_sub_mul_pow u hk']
    simp only [map_mul, map_pow]
    ring
  · intro h_step_hyp_42678 hu core_arithmetic_eq_lem_15176 j
    have h_eq_hyp_8526 : (-v).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (abs_lt_lem_228 + p * (a + b)) :=
      (MvPolynomial.mem_weightedHomogeneousSubmodule (CoreArithmeticNs2718 p) _ _ _).1
        (neg_mem ((MvPolynomial.mem_weightedHomogeneousSubmodule (CoreArithmeticNs2718 p) _ _ _).2 core_arithmetic_eq_lem_15176))
    rw [← MvPolynomial.mem_weightedHomogeneousSubmodule, h_step_hyp_45786, Polynomial.finset_sum_coeff]
    refine Submodule.sum_mem _ fun k hk => ?_
    have h_mem_hyp_2636 : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
    by_cases hjk : j ≤ k
    · by_cases hE : E < p * (a + b) * k
      · rw [(h_step_hyp_42678 k).2 hE, zero_mul, zero_mul]
        exact Submodule.zero_mem _
      · rw [MvPolynomial.mem_weightedHomogeneousSubmodule,
          witt_subspace_eq_lem_3092 E T abs_lt_lem_228 (p * (a + b)) j k hjk h_mem_hyp_2636 (Nat.le_of_not_lt hE)]
        have h3 : ((-v) ^ (k - j) * ((k.choose j : ℕ) : MatrixLinearNs1918 p)).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b)
            ((k - j) * (abs_lt_lem_228 + p * (a + b))) := by
          have hm := nsmul_mem ((MvPolynomial.mem_weightedHomogeneousSubmodule (CoreArithmeticNs2718 p) _ _ _).2
            (weighted_homog_prop_of_mvpoly_poly_lem_86 h_eq_hyp_8526 (k - j))) (k.choose j)
          rw [MvPolynomial.mem_weightedHomogeneousSubmodule, nsmul_eq_mul,
            mul_comm ((k.choose j : ℕ) : MatrixLinearNs1918 p) _] at hm
          exact hm
        exact (((h_step_hyp_42678 k).1).mul (weighted_homog_prop_of_mvpoly_poly_lem_86 hu (T - k))).mul h3
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, mul_zero]
      exact Submodule.zero_mem _

end Arithmetic2.Roth.WittSubspaceNs1056
