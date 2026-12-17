module

public import Proofs.Measure.MeasureGaloisNumberField204
public import Proofs.Measure.MeasureGaloisNumberFieldLe74

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs1799
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs3964

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sqrt_exists_lem : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m q : ℕ) [NeZero q] (a : aux_sym_4209 L) (X : aux_sym_1797 → aux_sym_8728 E.w.D q), E.AuxNs2627 m a q → AuxNs2909 X →
      aux_sym_7723 E.w.toExt (Real.sqrt E.sc.T) (E.sc.T ^ 3)⁻¹ (E.ℛ.aux_sym_3555 a q X) := by
  refine ⟨44, fun E hE m q _ a X hF hX => ?_⟩
  obtain ⟨hcR, h_step_35939, -⟩ := hE
  obtain ⟨hm1, hmn, h_step_38147, h_step_23016, h_step_12497⟩ := hF
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) ≤ E.Z := le_trans zero_le_one aux_sym_1266
  have hZT : E.Z ^ 12 ≤ E.sc.T := (pow_le_pow_right₀ aux_sym_1266 (by norm_num)).trans h_step_35939
  have h_step_6903 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m a := ⟨hm1, hmn, E.g, E.aux_sym_7415, E.fld_2971, h_step_23016⟩
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := by
      exact_mod_cast (Nat.lt_two_pow_self (n := Fintype.card E.w.D)).le
    have hP2 : (2 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by
      have h5 := E.aux_sym_10850
      exact_mod_cast (by omega : 2 ≤ (E.p.1.P : ℕ))
    calc (Fintype.card E.w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := h2
      _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := pow_le_pow_left₀ (by norm_num) hP2 _
      _ ≤ E.Z := E.pow_le
  have hsq : Real.sqrt E.Z ≤ E.Z :=
    (Real.sqrt_le_sqrt (by nlinarith : E.Z ≤ E.Z ^ 2)).trans_eq (Real.sqrt_sq h_step_1054)
  have h_step_52626 : E.Z ^ 3 ≤ E.sc.T ^ (1 / 4 : ℝ) := by
    have hs : 0 ≤ E.sc.T ^ (1 / 4 : ℝ) := Real.rpow_nonneg aux_sym_4786.le _
    have h4 : (E.sc.T ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = E.sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
      norm_num
    rw [← pow_le_pow_iff_left₀ (pow_nonneg h_step_1054 3) hs (by norm_num : (4 : ℕ) ≠ 0), h4, ← pow_mul]
    exact hZT
  have hm : (Fintype.card E.w.D : ℝ) * m * Real.log E.sc.Y ≤ E.sc.T ^ (1 / 4 : ℝ) := by
    have h_step_48837 : 0 ≤ (Fintype.card E.w.D : ℝ) * m := by positivity
    calc (Fintype.card E.w.D : ℝ) * m * Real.log E.sc.Y ≤ (Fintype.card E.w.D : ℝ) * m * E.Z :=
          mul_le_mul_of_nonneg_left (E.aux_sym_433.trans hsq) h_step_48837
      _ ≤ E.Z * E.Z * E.Z := mul_le_mul (mul_le_mul hD h_step_38147 (by positivity) h_step_1054) le_rfl h_step_1054 (mul_nonneg h_step_1054 h_step_1054)
      _ = E.Z ^ 3 := by ring
      _ ≤ E.sc.T ^ (1 / 4 : ℝ) := h_step_52626
  obtain ⟨z', hz', hd⟩ := AuxNs205.exp_of_log_card_lem E.ℛ (le_trans (by norm_num) hcR) h_step_6903 h_step_12497 hX hm (le_trans (by norm_num) hcR)
  refine ⟨z', hz', hd.trans ?_⟩
  have he : E.sc.e ≤ (E.sc.T ^ 6)⁻¹ :=
    E.aux_sym_7415.1.1.1.trans (inv_anti₀ (pow_pos aux_sym_4786 _) (pow_le_pow_right₀ aux_sym_9572 (by omega)))
  have h_step_24773 : E.sc.e * E.sc.T ^ 6 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right he (pow_pos aux_sym_4786 6).le
    rwa [inv_mul_cancel₀ (pow_ne_zero _ aux_sym_4786.ne')] at h
  have h1 : E.sc.e * E.sc.T ^ 5 * 2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ E.sc.T by linarith [E.sc.aux_sym_5686])
      (mul_nonneg E.sc.aux_sym_1729.le (pow_pos aux_sym_4786 5).le)
    calc E.sc.e * E.sc.T ^ 5 * 2 ≤ E.sc.e * E.sc.T ^ 5 * E.sc.T := h
      _ = E.sc.e * E.sc.T ^ 6 := by ring
      _ ≤ 1 := h_step_24773
  set u : ℝ := E.sc.T ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_14865 : u ^ 4 = E.sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have h_step_40253 : E.Z ^ 11 ≤ u := by
    rw [← pow_le_pow_iff_left₀ (pow_nonneg h_step_1054 11) hu0 (by norm_num : (4 : ℕ) ≠ 0), h_step_14865, ← pow_mul]
    exact h_step_35939
  have hfac : (2 : ℝ) * (Nat.factorial 21 : ℝ) ≤ u :=
    le_trans (by norm_num [Nat.factorial]) ((pow_le_pow_left₀ (by norm_num) E.aux_sym_5516 11).trans h_step_40253)
  have h2 : 2 * u ^ 20 ≤ Real.exp u := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp u hu0 21)
    rw [le_div_iff₀ (by positivity)]
    calc 2 * u ^ 20 * (Nat.factorial 21 : ℝ) = (2 * (Nat.factorial 21 : ℝ)) * u ^ 20 := by ring
      _ ≤ u * u ^ 20 := mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = u ^ 21 := by ring
  have hx : Real.exp (-u) * E.sc.T ^ 5 * 2 ≤ 1 := by
    have aux_sym_8951 : E.sc.T ^ 5 = u ^ 20 := by rw [← h_step_14865]; ring
    rw [aux_sym_8951, Real.exp_neg, mul_assoc, inv_mul_le_iff₀ (Real.exp_pos u), mul_one]
    linarith
  rw [← one_div, le_div_iff₀ (pow_pos aux_sym_4786 3)]
  linarith

end aux_sym_10207.AuxNs1799

end
