module
public import Proofs.Galois.GaloisNumberFieldMvpoly6

@[expose] public section

namespace aux_sym_5167.aux_sym_10678.AuxNs5246

open NumberField IsDedekindDomain aux_sym_5167.aux_sym_10678.Core

variable {L : Type} [Field L] [NumberField L]

theorem aux_lem_13206 {w : aux_sym_7730 L} {q : ℕ} (hw : Over w q) {u : ℤ}
    (hu : ¬ (q : ℤ) ∣ u) : (u : 𝓞 L) ∉ w.asIdeal := by
  intro hmem
  obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp hw.1).coprime_iff_not_dvd.2 hu
  have h : ((a * q + b * u : ℤ) : 𝓞 L) ∈ w.asIdeal := by
    push_cast
    exact add_mem (Ideal.mul_mem_left _ _ hw.2) (Ideal.mul_mem_left _ _ hmem)
  rw [hab, Int.cast_one] at h
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)

theorem aux_eq_lem_1352 {w : aux_sym_7730 L} {q : ℕ} (hw : Over w q) {u : ℤ}
    (hu : ¬ (q : ℤ) ∣ u) : w.valuation L (u : L) = 1 := by
  rw [show (u : L) = algebraMap (𝓞 L) L (u : 𝓞 L) from (map_intCast _ _).symm,
    HeightOneSpectrum.valuation_eq_one_iff_notMem]
  exact aux_lem_13206 hw hu

theorem aux_lt_lem_1058 {w : aux_sym_7730 L} {q : ℕ} (hw : Over w q) : w.valuation L (q : L) < 1 := by
  rw [show (q : L) = algebraMap (𝓞 L) L (q : 𝓞 L) from (map_natCast _ _).symm,
    HeightOneSpectrum.valuation_lt_one_iff_mem]
  exact hw.2

theorem aux_le_lem_4310 (w : aux_sym_7730 L) {x : L} (hx : IsIntegral ℤ x) :
    w.valuation L x ≤ 1 := by
  rw [show x = algebraMap (𝓞 L) L ⟨x, hx⟩ from rfl]
  exact w.valuation_le_one _

theorem aux_le_lem_6389 {w : aux_sym_7730 L} {q : ℕ} {v : ℤ} {y y' : L} (hw : Over w q) (aux_sym_6589 : v ≠ 0)
    (hyy' : y * y' = 1) (hy : IsIntegral ℤ ((v : L) * y)) (hy' : IsIntegral ℤ ((v : L) * y')) :
    0 < aux_sym_61 w (q : L) ∧ |aux_sym_61 w y| ≤ (padicValInt q v : ℤ) * aux_sym_61 w (q : L) := by
  haveI : Fact q.Prime := ⟨hw.1⟩
  obtain ⟨u, hu⟩ := padicValInt_dvd (p := q) v
  have h_step_22354 : ¬ (q : ℤ) ∣ u := by
    rintro ⟨c, rfl⟩
    have hdvd : (q : ℤ) ^ (padicValInt q v + 1) ∣ v := ⟨c, hu.trans (by ring)⟩
    rcases (padicValInt_dvd_iff (padicValInt q v + 1) v).1 hdvd with h | h
    · exact aux_sym_6589 h
    · omega
  have h_step_14786 : (v : L) = (q : L) ^ padicValInt q v * (u : L) := by
    have h := congrArg (fun t : ℤ => (t : L)) hu
    push_cast at h
    exact h
  have aux_sym_2439 : w.valuation L (q : L) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hw.1.ne_zero)
  have hy0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 (left_ne_zero_of_mul_eq_one hyy')
  have h_step_44101 : w.valuation L y' ≠ 0 := (Valuation.ne_zero_iff _).2 (right_ne_zero_of_mul_eq_one hyy')
  have h_step_54537 : w.valuation L (q : L) ^ padicValInt q v ≠ 0 := pow_ne_zero _ aux_sym_2439
  have h_step_2033 : w.valuation L (v : L) = w.valuation L (q : L) ^ padicValInt q v := by
    rw [h_step_14786, map_mul, map_pow, aux_eq_lem_1352 hw h_step_22354, mul_one]
  have hb : WithZero.log (w.valuation L (q : L)) < 0 := by
    rw [← WithZero.log_one, WithZero.log_lt_log aux_sym_2439 one_ne_zero]
    exact aux_lt_lem_1058 hw
  have key : ∀ z : L, w.valuation L z ≠ 0 → IsIntegral ℤ ((v : L) * z) →
      (padicValInt q v : ℤ) * WithZero.log (w.valuation L (q : L)) + WithZero.log (w.valuation L z) ≤ 0 := by
    intro z hz hint
    have h1 := aux_le_lem_4310 w hint
    rw [map_mul, h_step_2033] at h1
    rw [← WithZero.log_le_log (mul_ne_zero h_step_54537 hz) one_ne_zero, WithZero.log_one,
      WithZero.log_mul h_step_54537 hz, WithZero.log_pow, nsmul_eq_mul] at h1
    exact h1
  have h1 := key y hy0 hy
  have h2 := key y' h_step_44101 hy'
  have h3 : WithZero.log (w.valuation L y) + WithZero.log (w.valuation L y') = 0 := by
    rw [← WithZero.log_mul hy0 h_step_44101, ← map_mul, hyy', map_one, WithZero.log_one]
  unfold aux_sym_61
  refine ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem aux_sym_7097 : numberFieldDef_50 := by
  intro L _ _ w q v y y' hw aux_sym_6589 hyy' hy hy'
  obtain ⟨hq, hle⟩ := aux_le_lem_6389 hw aux_sym_6589 hyy' hy hy'
  have h_step_14299 : (0 : ℝ) < (aux_sym_61 w (q : L) : ℝ) := by exact_mod_cast hq
  unfold aux_sym_7136
  rw [abs_div, abs_of_pos h_step_14299, div_le_iff₀ h_step_14299]
  exact_mod_cast hle

end aux_sym_5167.aux_sym_10678.AuxNs5246
