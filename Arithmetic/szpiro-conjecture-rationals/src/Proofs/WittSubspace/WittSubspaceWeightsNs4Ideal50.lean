module
public import Proofs.WittSubspace.WittSubspaceWeightsNs4WittSubspaceNs338

@[expose] public section

namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4

open NumberField IsDedekindDomain Arithmetic2.WittSubspaceWeightNs10.Core

variable {L : Type} [Field L] [NumberField L]

theorem ideal_prop_lem_50 {w : CoreArithmeticInjNs2 L} {q : ℕ} (hw : Over w q) {u : ℤ}
    (hu : ¬ (q : ℤ) ∣ u) : (u : 𝓞 L) ∉ w.asIdeal := by
  intro hmem
  obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp hw.1).coprime_iff_not_dvd.2 hu
  have h : ((a * q + b * u : ℤ) : 𝓞 L) ∈ w.asIdeal := by
    push_cast
    exact add_mem (Ideal.mul_mem_left _ _ hw.2) (Ideal.mul_mem_left _ _ hmem)
  rw [hab, Int.cast_one] at h
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)

theorem val_eq_lem_34 {w : CoreArithmeticInjNs2 L} {q : ℕ} (hw : Over w q) {u : ℤ}
    (hu : ¬ (q : ℤ) ∣ u) : w.valuation L (u : L) = 1 := by
  rw [show (u : L) = algebraMap (𝓞 L) L (u : 𝓞 L) from (map_intCast _ _).symm,
    HeightOneSpectrum.valuation_eq_one_iff_notMem]
  exact ideal_prop_lem_50 hw hu

theorem val_lt_of_prime_spectrum_ideal_norm_lem_2 {w : CoreArithmeticInjNs2 L} {q : ℕ} (hw : Over w q) : w.valuation L (q : L) < 1 := by
  rw [show (q : L) = algebraMap (𝓞 L) L (q : 𝓞 L) from (map_natCast _ _).symm,
    HeightOneSpectrum.valuation_lt_one_iff_mem]
  exact hw.2

theorem val_le_of_prime_spectrum_lem_26 (w : CoreArithmeticInjNs2 L) {x : L} (hx : IsIntegral ℤ x) :
    w.valuation L x ≤ 1 := by
  rw [show x = algebraMap (𝓞 L) L ⟨x, hx⟩ from rfl]
  exact w.valuation_le_one _

theorem padic_val_abs_le_lem_2 {w : CoreArithmeticInjNs2 L} {q : ℕ} {v : ℤ} {y y' : L} (hw : Over w q) (core_arithmetic_eq_lem_15176 : v ≠ 0)
    (hyy' : y * y' = 1) (hy : IsIntegral ℤ ((v : L) * y)) (hy' : IsIntegral ℤ ((v : L) * y')) :
    0 < nat_deg_exists_lem w (q : L) ∧ |nat_deg_exists_lem w y| ≤ (padicValInt q v : ℤ) * nat_deg_exists_lem w (q : L) := by
  haveI : Fact q.Prime := ⟨hw.1⟩
  obtain ⟨u, hu⟩ := padicValInt_dvd (p := q) v
  have h_eq_hyp_3954 : ¬ (q : ℤ) ∣ u := by
    rintro ⟨c, rfl⟩
    have hdvd : (q : ℤ) ^ (padicValInt q v + 1) ∣ v := ⟨c, hu.trans (by ring)⟩
    rcases (padicValInt_dvd_iff (padicValInt q v + 1) v).1 hdvd with h | h
    · exact core_arithmetic_eq_lem_15176 h
    · omega
  have h_step_hyp_16782 : (v : L) = (q : L) ^ padicValInt q v * (u : L) := by
    have h := congrArg (fun t : ℤ => (t : L)) hu
    push_cast at h
    exact h
  have polynomial_rings_eq_lem_1442 : w.valuation L (q : L) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hw.1.ne_zero)
  have hy0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 (left_ne_zero_of_mul_eq_one hyy')
  have h_ne_zero_hyp_1612 : w.valuation L y' ≠ 0 := (Valuation.ne_zero_iff _).2 (right_ne_zero_of_mul_eq_one hyy')
  have h_le_hyp_15018 : w.valuation L (q : L) ^ padicValInt q v ≠ 0 := pow_ne_zero _ polynomial_rings_eq_lem_1442
  have h_step_hyp_2370 : w.valuation L (v : L) = w.valuation L (q : L) ^ padicValInt q v := by
    rw [h_step_hyp_16782, map_mul, map_pow, val_eq_lem_34 hw h_eq_hyp_3954, mul_one]
  have hb : WithZero.log (w.valuation L (q : L)) < 0 := by
    rw [← WithZero.log_one, WithZero.log_lt_log polynomial_rings_eq_lem_1442 one_ne_zero]
    exact val_lt_of_prime_spectrum_ideal_norm_lem_2 hw
  have key : ∀ z : L, w.valuation L z ≠ 0 → IsIntegral ℤ ((v : L) * z) →
      (padicValInt q v : ℤ) * WithZero.log (w.valuation L (q : L)) + WithZero.log (w.valuation L z) ≤ 0 := by
    intro z hz hint
    have h1 := val_le_of_prime_spectrum_lem_26 w hint
    rw [map_mul, h_step_hyp_2370] at h1
    rw [← WithZero.log_le_log (mul_ne_zero h_le_hyp_15018 hz) one_ne_zero, WithZero.log_one,
      WithZero.log_mul h_le_hyp_15018 hz, WithZero.log_pow, nsmul_eq_mul] at h1
    exact h1
  have h1 := key y hy0 hy
  have h2 := key y' h_ne_zero_hyp_1612 hy'
  have h3 : WithZero.log (w.valuation L y) + WithZero.log (w.valuation L y') = 0 := by
    rw [← WithZero.log_mul hy0 h_ne_zero_hyp_1612, ← map_mul, hyy', map_one, WithZero.log_one]
  unfold nat_deg_exists_lem
  refine ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem witt_subspace_eq_lem_2268 : PadicValAbsStruct := by
  intro L _ _ w q v y y' hw core_arithmetic_eq_lem_15176 hyy' hy hy'
  obtain ⟨hq, hle⟩ := padic_val_abs_le_lem_2 hw core_arithmetic_eq_lem_15176 hyy' hy hy'
  have h_step_hyp_16228 : (0 : ℝ) < (nat_deg_exists_lem w (q : L) : ℝ) := by exact_mod_cast hq
  unfold matrix_linear_eventually_lem_124
  rw [abs_div, abs_of_pos h_step_hyp_16228, div_le_iff₀ h_step_hyp_16228]
  exact_mod_cast hle

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
