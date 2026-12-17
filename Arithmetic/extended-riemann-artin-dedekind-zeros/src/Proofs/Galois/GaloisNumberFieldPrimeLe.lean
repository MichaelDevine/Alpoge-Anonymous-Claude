module

public import Proofs.General.ExpLog6

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs6602

theorem aux_le_lem_5862 {Q : ℕ} (hQ : 2 ≤ Q) {u q : ℝ} (hu : 0 < u) (h_step_39948 : u ≤ q) :
    ∃ r : ℕ, (Q : ℝ) ^ r * u ≤ q ∧ q < (Q : ℝ) ^ (r + 1) * u := by
  classical
  have h_step_8187 : (1 : ℝ) < Q := by exact_mod_cast hQ
  have hex : ∃ r : ℕ, q < (Q : ℝ) ^ r * u := by
    obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (q / u) h_step_8187
    exact ⟨r, by rwa [div_lt_iff₀ hu] at hr⟩
  have hr₀ : q < (Q : ℝ) ^ Nat.find hex * u := Nat.find_spec hex
  have aux_sym_8036 : Nat.find hex ≠ 0 := by
    intro h
    rw [h, pow_zero, one_mul] at hr₀
    linarith
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero aux_sym_8036
  refine ⟨r, ?_, by rw [show r + 1 = Nat.find hex by omega]; exact hr₀⟩
  exact not_lt.mp (Nat.find_min hex (show r < Nat.find hex by omega))

theorem log_card_le_of_finset_lem_15 {h : AuxStruct6 L} {c : FinsetStruct h.toExt} (S : ∀ p : aux_sym_360 L, AuxNs2966 h c p) (s : Finset (aux_sym_360 L)) {M ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (hP : ∀ p ∈ s, ((p.1.P : ℕ) : ℝ) ≤ M) (hlen : ∀ p ∈ s, (S p).len ≤ ℓ) :
    aux_sym_153 S s ≤ s.card * (Real.log M * ℓ) := by
  unfold aux_sym_153
  calc ∑ p ∈ s, h.logCardDef_9 p * (S p).len ≤ ∑ _p ∈ s, Real.log M * ℓ := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hP0 : (0 : ℝ) < ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.pos
        have h_step_17229 : 0 ≤ Real.log ((p.1.P : ℕ) : ℝ) := Real.log_natCast_nonneg _
        have hw0 : 0 ≤ h.logCardDef_9 p := div_nonneg h_step_17229 (Nat.cast_nonneg _)
        have hw : h.logCardDef_9 p ≤ Real.log M := by
          have h_step_5770 : Real.log ((p.1.P : ℕ) : ℝ) ≤ Real.log M := Real.log_le_log hP0 (hP p hp)
          refine le_trans ?_ h_step_5770
          unfold Ext.logCardDef_9
          rcases Nat.eq_zero_or_pos (Fintype.card h.D) with h0 | h0
          · rw [h0, Nat.cast_zero, div_zero]; exact h_step_17229
          · exact div_le_self h_step_17229 (by exact_mod_cast h0)
        calc h.logCardDef_9 p * (S p).len ≤ h.logCardDef_9 p * ℓ := mul_le_mul_of_nonneg_left (hlen p hp) hw0
          _ ≤ Real.log M * ℓ := mul_le_mul_of_nonneg_right hw hℓ
    _ = s.card * (Real.log M * ℓ) := by rw [Finset.sum_const, nsmul_eq_mul]

theorem number_field_prime_le_lem (L : Type) [Field L] [NumberField L] :
    ∃ Q : ℕ, Q.Prime ∧ 5 ≤ Q ∧ ¬ (Q : ℤ) ∣ NumberField.discr L := by
  obtain ⟨Q, hQ, hQp⟩ := Nat.exists_infinite_primes (5 + (NumberField.discr L).natAbs)
  refine ⟨Q, hQp, by omega, fun hd => ?_⟩
  have h0 : NumberField.discr L ≠ 0 := NumberField.discr_ne_zero L
  have h1 : Q ∣ (NumberField.discr L).natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hd
    simpa using this
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr h0) h1
  omega

end AuxNs6602

end aux_sym_10207
