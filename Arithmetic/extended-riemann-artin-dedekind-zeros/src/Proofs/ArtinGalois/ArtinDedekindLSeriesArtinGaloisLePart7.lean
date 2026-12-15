module

public import Proofs.CoreArithmetic.ArtinGaloisNs3036CoreArithmetic1700

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs3036

theorem artin_galois_le_lem_2068 {Q : ℕ} (hQ : 2 ≤ Q) {u q : ℝ} (hu : 0 < u) (h_mem_hyp_3092 : u ≤ q) :
    ∃ r : ℕ, (Q : ℝ) ^ r * u ≤ q ∧ q < (Q : ℝ) ^ (r + 1) * u := by
  classical
  have h_step_hyp_9322 : (1 : ℝ) < Q := by exact_mod_cast hQ
  have hex : ∃ r : ℕ, q < (Q : ℝ) ^ r * u := by
    obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (q / u) h_step_hyp_9322
    exact ⟨r, by rwa [div_lt_iff₀ hu] at hr⟩
  have hr₀ : q < (Q : ℝ) ^ Nat.find hex * u := Nat.find_spec hex
  have coeff_ne_zero_of_val_lem : Nat.find hex ≠ 0 := by
    intro h
    rw [h, pow_zero, one_mul] at hr₀
    linarith
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero coeff_ne_zero_of_val_lem
  refine ⟨r, ?_, by rw [show r + 1 = Nat.find hex by omega]; exact hr₀⟩
  exact not_lt.mp (Nat.find_min hex (show r < Nat.find hex by omega))

theorem log_card_le_lem_174 {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt} (S : ∀ p : CoreArithmeticNs226 L, ConvexMeasureIncNs h c p) (s : Finset (CoreArithmeticNs226 L)) {M ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (hP : ∀ p ∈ s, ((p.1.P : ℕ) : ℝ) ≤ M) (hlen : ∀ p ∈ s, (S p).len ≤ ℓ) :
    matrixLinearDef_20 S s ≤ s.card * (Real.log M * ℓ) := by
  unfold matrixLinearDef_20
  calc ∑ p ∈ s, h.galoisLogCardDef p * (S p).len ≤ ∑ _p ∈ s, Real.log M * ℓ := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hP0 : (0 : ℝ) < ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.pos
        have h_ne_zero_hyp_608 : 0 ≤ Real.log ((p.1.P : ℕ) : ℝ) := Real.log_natCast_nonneg _
        have hw0 : 0 ≤ h.galoisLogCardDef p := div_nonneg h_ne_zero_hyp_608 (Nat.cast_nonneg _)
        have hw : h.galoisLogCardDef p ≤ Real.log M := by
          have h_log_le_hyp_124 : Real.log ((p.1.P : ℕ) : ℝ) ≤ Real.log M := Real.log_le_log hP0 (hP p hp)
          refine le_trans ?_ h_log_le_hyp_124
          unfold Ext.galoisLogCardDef
          rcases Nat.eq_zero_or_pos (Fintype.card h.D) with h0 | h0
          · rw [h0, Nat.cast_zero, div_zero]; exact h_ne_zero_hyp_608
          · exact div_le_self h_ne_zero_hyp_608 (by exact_mod_cast h0)
        calc h.galoisLogCardDef p * (S p).len ≤ h.galoisLogCardDef p * ℓ := mul_le_mul_of_nonneg_left (hlen p hp) hw0
          _ ≤ Real.log M * ℓ := mul_le_mul_of_nonneg_right hw hℓ
    _ = s.card * (Real.log M * ℓ) := by rw [Finset.sum_const, nsmul_eq_mul]

theorem discr_prime_le_lem (L : Type) [Field L] [NumberField L] :
    ∃ Q : ℕ, Q.Prime ∧ 5 ≤ Q ∧ ¬ (Q : ℤ) ∣ NumberField.discr L := by
  obtain ⟨Q, hQ, hQp⟩ := Nat.exists_infinite_primes (5 + (NumberField.discr L).natAbs)
  refine ⟨Q, hQp, by omega, fun hd => ?_⟩
  have h0 : NumberField.discr L ≠ 0 := NumberField.discr_ne_zero L
  have h1 : Q ∣ (NumberField.discr L).natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hd
    simpa using this
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr h0) h1
  omega

end ArtinGaloisNs3036

end ArtinDedekindLSeries
