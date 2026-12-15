module
public import Proofs.CoreArithmetic.CorollariesPolyCoeffNat

@[expose] public section

namespace Corollaries

open PowerSeries

private lemma core_arithmetic_ne_zero_lem_412 (K : Type) [Field K] [CharZero K] (n : ℕ) :
    (((6 * (3 * n + 1).factorial : ℕ) : K) ^ (100 * n)) ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.mul_ne_zero (by norm_num) (Nat.factorial_ne_zero _)))

private lemma witt_subspace_eq_lem_1522 (K : Type) [Field K] [CharZero K] (u : K) (Q : Polynomial ℤ) :
    Polynomial.aeval u (Q.map (Int.castRingHom ℚ)) = Polynomial.aeval u Q := by
  rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]

theorem core_arithmetic_eq_lem_2286 : IsCoreArithmeticEqPred462 := by
  intro hP hI j₀ hj
  obtain ⟨p, IsPolyCoeffNatDegLePred6, hiff⟩ := hP j₀ hj
  have core_arithmetic_eq_lem_7230 : ∀ (K : Type) [Field K] [CharZero K] (u : K), u ≠ 0 →
      IsMvpolyPolyCoeffEqZeroPred2 (j₀ : K) u (PowerSeries.mk fun n => Polynomial.aeval u (p n)) :=
    fun K _ _ u hu => (hiff K u _ hu).2 fun n => by rw [coeff_mk]
  choose Q hQ hQb using hI j₀ p hj IsPolyCoeffNatDegLePred6 core_arithmetic_eq_lem_7230
  refine ⟨Q, fun n => ⟨?_, hQb n⟩, ?_⟩
  · rw [← Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)),
      hQ n]
    exact (Polynomial.natDegree_smul_le _ _).trans (IsPolyCoeffNatDegLePred6 n)
  · intro K _ _ u φ hu
    rw [hiff K u φ hu]
    refine forall_congr' fun n => ?_
    rw [← witt_subspace_eq_lem_1522 K u, hQ n, map_smul, Algebra.smul_def]
    simp only [map_pow, map_natCast]
    exact (mul_right_inj' (core_arithmetic_ne_zero_lem_412 K n)).symm

end Corollaries
