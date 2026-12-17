module
public import Proofs.Polynomial.PolyPowerSeriesCoeff4

@[expose] public section

namespace AuxNs3019

open PowerSeries

private lemma aux_ne_zero_lem_608 (K : Type) [Field K] [CharZero K] (n : ℕ) :
    (((6 * (3 * n + 1).factorial : ℕ) : K) ^ (100 * n)) ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.mul_ne_zero (by norm_num) (Nat.factorial_ne_zero _)))

private lemma aeval_eq_of_poly_lem_21 (K : Type) [Field K] [CharZero K] (u : K) (Q : Polynomial ℤ) :
    Polynomial.aeval u (Q.map (Int.castRingHom ℚ)) = Polynomial.aeval u Q := by
  rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]

theorem aux_lem_3108 : auxDef_2224 := by
  intro hP hI j₀ hj
  obtain ⟨p, aux_sym_8921, hiff⟩ := hP j₀ hj
  have aux_sym_3246 : ∀ (K : Type) [Field K] [CharZero K] (u : K), u ≠ 0 →
      auxDef_9398 (j₀ : K) u (PowerSeries.mk fun n => Polynomial.aeval u (p n)) :=
    fun K _ _ u hu => (hiff K u _ hu).2 fun n => by rw [coeff_mk]
  choose Q hQ hQb using hI j₀ p hj aux_sym_8921 aux_sym_3246
  refine ⟨Q, fun n => ⟨?_, hQb n⟩, ?_⟩
  · rw [← Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)),
      hQ n]
    exact (Polynomial.natDegree_smul_le _ _).trans (aux_sym_8921 n)
  · intro K _ _ u φ hu
    rw [hiff K u φ hu]
    refine forall_congr' fun n => ?_
    rw [← aeval_eq_of_poly_lem_21 K u, hQ n, map_smul, Algebra.smul_def]
    simp only [map_pow, map_natCast]
    exact (mul_right_inj' (aux_ne_zero_lem_608 K n)).symm

end AuxNs3019
