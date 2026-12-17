module
public import Proofs.MvPolynomial.MvpolyPolyDet

@[expose] public section

namespace aux_sym_5167.AuxNs191.aux_sym_9507

private theorem of_mvpoly_lem_402 {σ R : Type} [CommSemiring R] {w : σ → ℕ}
    {φ : MvPolynomial σ R} {m : ℕ} (h : φ.IsWeightedHomogeneous w m) (n : ℕ) :
    (φ ^ n).IsWeightedHomogeneous w (n * m) := by
  induction n with
  | zero => simpa using MvPolynomial.isWeightedHomogeneous_one (σ := σ) (R := R) w
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul h

private theorem aux_eq_lem_14437 (E T w P j k : ℕ) (hjk : j ≤ k) (h_step_33949 : k ≤ T) (hE : P * k ≤ E) :
    E + T * w - j * (w + P) = E - P * k + (T - k) * w + (k - j) * (w + P) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = j + d := ⟨k - j, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, T = j + d + e := ⟨T - (j + d), by omega⟩
  obtain ⟨f, rfl⟩ : ∃ f, E = P * (j + d) + f := ⟨E - P * (j + d), (Nat.add_sub_cancel' hE).symm⟩
  simp only [Nat.add_sub_cancel_left]
  apply Nat.sub_eq_of_eq_add
  ring

theorem aux_lem_17156 : polyPrimeFinsetDef_3 := by
  intro p _ a b E T aux_sym_4892 u v Q hQ
  obtain ⟨aux_sym_3604, h_step_40429⟩ : ∃ aux_sym_3604 : aux_sym_1448 p, aux_sym_3604 = ∑ k ∈ Finset.range (T + 1),
      Polynomial.C (Q.coeff k * u ^ (T - k)) * (Polynomial.X + Polynomial.C (-v)) ^ k := ⟨_, rfl⟩
  have aux_sym_8921 : aux_sym_3604.natDegree < T + 1 := by
    rw [h_step_40429]
    refine Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_)
    have hk' : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans ?_)
    rw [Polynomial.natDegree_X_add_C, mul_one]
    exact hk'
  refine ⟨aux_sym_3604.coeff, ?_, ?_⟩
  · have hcomp : Polynomial.eval₂ Polynomial.C (Polynomial.C u * Polynomial.X + Polynomial.C v) aux_sym_3604 =
        ∑ j ∈ Finset.range (T + 1), Polynomial.C (aux_sym_3604.coeff j) *
          (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j :=
      Polynomial.eval₂_eq_sum_range' _ aux_sym_8921 _
    rw [← hcomp, h_step_40429]
    simp only [Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
      Polynomial.eval₂_add, Polynomial.eval₂_X]
    conv_lhs => rw [Q.as_sum_range' (T + 1) (Nat.lt_succ_of_le hQ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_neg, add_neg_cancel_right, mul_pow,
      ← pow_sub_mul_pow u hk']
    simp only [map_mul, map_pow]
    ring
  · intro h_step_37681 hu aux_sym_6589 j
    have h_step_48820 : (-v).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (aux_sym_4892 + p * (a + b)) :=
      (MvPolynomial.mem_weightedHomogeneousSubmodule (aux_sym_7328 p) _ _ _).1
        (neg_mem ((MvPolynomial.mem_weightedHomogeneousSubmodule (aux_sym_7328 p) _ _ _).2 aux_sym_6589))
    rw [← MvPolynomial.mem_weightedHomogeneousSubmodule, h_step_40429, Polynomial.finset_sum_coeff]
    refine Submodule.sum_mem _ fun k hk => ?_
    have h_step_33949 : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
    by_cases hjk : j ≤ k
    · by_cases hE : E < p * (a + b) * k
      · rw [(h_step_37681 k).2 hE, zero_mul, zero_mul]
        exact Submodule.zero_mem _
      · rw [MvPolynomial.mem_weightedHomogeneousSubmodule,
          aux_eq_lem_14437 E T aux_sym_4892 (p * (a + b)) j k hjk h_step_33949 (Nat.le_of_not_lt hE)]
        have h3 : ((-v) ^ (k - j) * ((k.choose j : ℕ) : aux_sym_7579 p)).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b)
            ((k - j) * (aux_sym_4892 + p * (a + b))) := by
          have hm := nsmul_mem ((MvPolynomial.mem_weightedHomogeneousSubmodule (aux_sym_7328 p) _ _ _).2
            (of_mvpoly_lem_402 h_step_48820 (k - j))) (k.choose j)
          rw [MvPolynomial.mem_weightedHomogeneousSubmodule, nsmul_eq_mul,
            mul_comm ((k.choose j : ℕ) : aux_sym_7579 p) _] at hm
          exact hm
        exact (((h_step_37681 k).1).mul (of_mvpoly_lem_402 hu (T - k))).mul h3
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, mul_zero]
      exact Submodule.zero_mem _

end aux_sym_5167.AuxNs191.aux_sym_9507
